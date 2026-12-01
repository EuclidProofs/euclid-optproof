//! Differential CU harness: runs the same SPL-Token instructions against two p-token
//! ELFs (original vs Euclid-patched) inside Agave's real runtime (via Mollusk) and
//! checks that every observable result is identical while comparing compute units.
use mollusk_svm::Mollusk;
use solana_account::Account;
use solana_instruction::{AccountMeta, Instruction};
use solana_pubkey::Pubkey;
use std::str::FromStr;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E3779B97F4A7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: u64) -> u64 { self.next() % n }
    fn chance(&mut self, pct: u64) -> bool { self.below(100) < pct }
}

fn copt(v: Option<&Pubkey>) -> Vec<u8> {
    let mut o = vec![];
    match v { Some(k) => { o.extend(1u32.to_le_bytes()); o.extend(k.to_bytes()); } None => { o.extend(0u32.to_le_bytes()); o.extend([0u8; 32]); } }
    o
}
fn mint_data(auth: Option<&Pubkey>, supply: u64, decimals: u8, init: bool, freeze: Option<&Pubkey>) -> Vec<u8> {
    let mut d = copt(auth);
    d.extend(supply.to_le_bytes()); d.push(decimals); d.push(init as u8); d.extend(copt(freeze));
    assert_eq!(d.len(), 82); d
}
fn acct_data(mint: &Pubkey, owner: &Pubkey, amount: u64, delegate: Option<&Pubkey>, state: u8, delegated: u64, close: Option<&Pubkey>) -> Vec<u8> {
    let mut d = vec![];
    d.extend(mint.to_bytes()); d.extend(owner.to_bytes()); d.extend(amount.to_le_bytes());
    d.extend(copt(delegate)); d.push(state); d.extend(0u32.to_le_bytes()); d.extend(0u64.to_le_bytes());
    d.extend(delegated.to_le_bytes()); d.extend(copt(close));
    assert_eq!(d.len(), 165); d
}

struct Case { name: String, ix: Instruction, accounts: Vec<(Pubkey, Account)> }

fn gen_case(r: &mut Rng, pid: &Pubkey, i: usize) -> Case {
    let owner = Pubkey::new_unique();
    let other = Pubkey::new_unique();
    let delegate = Pubkey::new_unique();
    let mint = Pubkey::new_unique();
    let mint2 = Pubkey::new_unique();
    let src = Pubkey::new_unique();
    let dst = Pubkey::new_unique();
    let decimals = (r.below(10)) as u8;
    let mint_auth = if r.chance(85) { owner } else { other };
    let freeze_auth = if r.chance(50) { Some(owner) } else { None };
    let supply = 1_000_000_000u64 + r.below(1 << 40);
    let bal = if r.chance(10) { 0 } else { r.below(1_000_000) };
    let amount = match r.below(5) { 0 => 0, 1 => bal, 2 => bal + 1 + r.below(10), _ => r.below(bal + 1) };
    let dst_mint = if r.chance(8) { mint2 } else { mint };
    let src_state = if r.chance(8) { 2 } else { 1 }; // 2 = frozen
    let has_delegate = r.chance(25);
    let delegated = if has_delegate { r.below(bal + 2) } else { 0 };
    let signer = if r.chance(85) { owner } else if has_delegate && r.chance(50) { delegate } else { other };
    let is_signer = r.chance(92);
    let lam = 10_000_000u64;
    let tok = |d: Vec<u8>| Account { lamports: lam, data: d, owner: *pid, executable: false, rent_epoch: 0 };
    let mint_acc = tok(mint_data(Some(&mint_auth), supply, decimals, true, freeze_auth.as_ref()));
    let src_acc = tok(acct_data(&mint, &owner, bal, if has_delegate { Some(&delegate) } else { None }, src_state, delegated, None));
    let dst_acc = tok(acct_data(&dst_mint, &other, r.below(1_000_000), None, 1, 0, None));
    let sys = Account { lamports: lam, data: vec![], owner: Pubkey::default(), executable: false, rent_epoch: 0 };
    let w = |k: Pubkey| AccountMeta::new(k, false);
    let ro = |k: Pubkey| AccountMeta::new_readonly(k, false);
    let sg = |k: Pubkey| AccountMeta::new_readonly(k, is_signer);
    let dec_arg = if r.chance(90) { decimals } else { decimals.wrapping_add(1) };
    let kind = r.below(17);
    let (name, data, metas, accs): (&str, Vec<u8>, Vec<AccountMeta>, Vec<(Pubkey, Account)>) = match kind {
        0 => ("Transfer", [vec![3], amount.to_le_bytes().to_vec()].concat(), vec![w(src), w(dst), sg(signer)],
              vec![(src, src_acc), (dst, dst_acc), (signer, sys)]),
        1 => ("TransferChecked", [vec![12], amount.to_le_bytes().to_vec(), vec![dec_arg]].concat(), vec![w(src), ro(mint), w(dst), sg(signer)],
              vec![(src, src_acc), (mint, mint_acc), (dst, dst_acc), (signer, sys)]),
        2 => ("MintTo", [vec![7], amount.to_le_bytes().to_vec()].concat(), vec![w(mint), w(src), sg(signer)],
              vec![(mint, mint_acc), (src, src_acc), (signer, sys)]),
        3 => ("MintToChecked", [vec![14], amount.to_le_bytes().to_vec(), vec![dec_arg]].concat(), vec![w(mint), w(src), sg(signer)],
              vec![(mint, mint_acc), (src, src_acc), (signer, sys)]),
        4 => ("Burn", [vec![8], amount.to_le_bytes().to_vec()].concat(), vec![w(src), w(mint), sg(signer)],
              vec![(src, src_acc), (mint, mint_acc), (signer, sys)]),
        5 => ("BurnChecked", [vec![15], amount.to_le_bytes().to_vec(), vec![dec_arg]].concat(), vec![w(src), w(mint), sg(signer)],
              vec![(src, src_acc), (mint, mint_acc), (signer, sys)]),
        6 => ("Approve", [vec![4], amount.to_le_bytes().to_vec()].concat(), vec![w(src), ro(delegate), sg(signer)],
              vec![(src, src_acc), (delegate, sys.clone()), (signer, sys)]),
        7 => ("ApproveChecked", [vec![13], amount.to_le_bytes().to_vec(), vec![dec_arg]].concat(), vec![w(src), ro(mint), ro(delegate), sg(signer)],
              vec![(src, src_acc), (mint, mint_acc), (delegate, sys.clone()), (signer, sys)]),
        8 => ("Revoke", vec![5], vec![w(src), sg(signer)], vec![(src, src_acc), (signer, sys)]),
        9 => {
            let a = tok(acct_data(&mint, &owner, if r.chance(70) { 0 } else { bal }, None, src_state, 0, None));
            ("CloseAccount", vec![9], vec![w(src), w(dst), sg(signer)], vec![(src, a), (dst, sys.clone()), (signer, sys)])
        }
        10 => ("FreezeAccount", vec![10], vec![w(src), ro(mint), sg(signer)], vec![(src, src_acc), (mint, mint_acc), (signer, sys)]),
        11 => ("ThawAccount", vec![11], vec![w(src), ro(mint), sg(signer)], vec![(src, src_acc), (mint, mint_acc), (signer, sys)]),
        12 => {
            let m = tok(vec![0u8; 82]);
            let mut d = vec![20, decimals]; d.extend(owner.to_bytes());
            if r.chance(50) { d.push(1); d.extend(other.to_bytes()); } else { d.push(0); }
            ("InitializeMint2", d, vec![w(mint)], vec![(mint, m)])
        }
        13 => {
            let a = tok(vec![0u8; 165]);
            let mut d = vec![18]; d.extend(owner.to_bytes());
            ("InitializeAccount3", d, vec![w(src), ro(mint)], vec![(src, a), (mint, mint_acc)])
        }
        14 => ("GetAccountDataSize", vec![21], vec![ro(mint)], vec![(mint, mint_acc)]),
        15 => ("AmountToUiAmount", [vec![23], amount.to_le_bytes().to_vec()].concat(), vec![ro(mint)], vec![(mint, mint_acc)]),
        _ => {
            let mut d = vec![6, 0]; // SetAuthority, AuthorityType::MintTokens
            if r.chance(70) { d.push(1); d.extend(delegate.to_bytes()); } else { d.push(0); }
            ("SetAuthority", d, vec![w(mint), sg(signer)], vec![(mint, mint_acc), (signer, sys)])
        }
    };
    Case { name: format!("{name}#{i}"), ix: Instruction { program_id: *pid, accounts: metas, data }, accounts: accs }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let (orig, patched, n): (&str, &str, usize) = (&args[1], &args[2], args.get(3).map(|s| s.parse().unwrap()).unwrap_or(5000));
    let pid = Pubkey::from_str("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA").unwrap();
    let loader = mollusk_svm::program::loader_keys::LOADER_V3;
    let mut ma = Mollusk::default();
    ma.add_program_with_loader_and_elf(&pid, &loader, &std::fs::read(orig).unwrap());
    let mut mb = Mollusk::default();
    mb.add_program_with_loader_and_elf(&pid, &loader, &std::fs::read(patched).unwrap());
    let mut r = Rng(0xE0C11D);
    let mut stats: std::collections::BTreeMap<String, (u64, u64, u64, u64, u64)> = Default::default(); // n, ok, cu_a, cu_b, mismatches
    let mut mismatches = 0u64;
    let mut csv = String::from("instruction,ok,cu_original,cu_patched,identical\n");
    for i in 0..n {
        let c = gen_case(&mut r, &pid, i);
        let a = ma.process_instruction(&c.ix, &c.accounts);
        let b = mb.process_instruction(&c.ix, &c.accounts);
        let same = a.raw_result == b.raw_result && a.return_data == b.return_data && a.resulting_accounts == b.resulting_accounts
            && b.compute_units_consumed <= a.compute_units_consumed;
        let key = c.name.split('#').next().unwrap().to_string();
        csv.push_str(&format!("{},{},{},{},{}\n", key, a.raw_result.is_ok(), a.compute_units_consumed, b.compute_units_consumed, same));
        let e = stats.entry(key).or_default();
        e.0 += 1; if a.raw_result.is_ok() { e.1 += 1; }
        e.2 += a.compute_units_consumed; e.3 += b.compute_units_consumed;
        if !same { e.4 += 1; mismatches += 1;
            eprintln!("MISMATCH {} a={:?}/{} b={:?}/{}", c.name, a.raw_result, a.compute_units_consumed, b.raw_result, b.compute_units_consumed); }
    }
    if let Some(path) = args.get(4) { std::fs::write(path, &csv).unwrap(); }
    print!("{{\"cases\":{n},\"mismatches\":{mismatches},\"by_instruction\":{{");
    let mut first = true;
    for (k, (cnt, ok, ca, cb, mm)) in &stats {
        if !first { print!(","); } first = false;
        print!("\"{k}\":{{\"cases\":{cnt},\"succeeded\":{ok},\"cu_original\":{ca},\"cu_patched\":{cb},\"mismatches\":{mm}}}");
    }
    println!("}}}}");
}
