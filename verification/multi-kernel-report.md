# Independent 3-Kernel Verification Report — JSP-000475 (Exact Commit `f20014c088ec`)

This report records independent multi-kernel verification of **exact, unmodified Proof Commit A** (`f20014c088ec9c31235263b7ff6b1ba1bf4174b5`, identical tree to server-signed PR #1 merge `970098e9e2d42a80fd803d44dd55069d484322a1`, born-immutable release `v1.0.0-proof`, Lean `v4.36.0`, `JSP-000475` / Erdős Problem #586 / Schinzel's conjecture).

- **Proof Commit A**: `f20014c088ec9c31235263b7ff6b1ba1bf4174b5`
- **Exporter**: `leanexport` (`lean4export` `3.1.0`) built on `leanprover/lean4:v4.36.0` (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
- **Export format**: `3.1.0` NDJSON (`Solution -- Erdos586.erdos_586 JSP000475Audit.ambient_erdos_586_pure_mathlib JSP000475Palomar.ambient_erdos_586_pure_mathlib`, **3/3** target and bridge declarations present)
- **Export artifact**: `289,192,944` bytes (`5,373,369` lines), deterministic SHA-256 `dc1b1599babcc50b7cd8bf668b285d7f6b5d3846e4b8c1e7280c70820d41e5cd` (verified identical across two exports: `8.45s` / `3,890,964 KB` RSS and `8.74s` / `3,891,204 KB` RSS; temporary NDJSON deleted after verification)
- **All axioms in export**: `['Classical.choice', 'Quot.sound', 'propext']`
- **Kernel 1 (`Lean v4.36.0` + `leanchecker`)**: **PASS** — `lake env lean --trust=0 -DwarningAsError=true` exit `0` (`0` warnings) on all **8/8** non-Challenge `.lean` files; per-leaf `leanchecker` exit `0` on all **7/7** non-Challenge leaf modules:
  - `JSP000475.PrimeCert`: `2.72s`, `3,104,904 KB` RSS
  - `JSP000475.Antichains`: `3.03s`, `3,112,152 KB` RSS
  - `JSP000475.PrimeLower`: `2.71s`, `3,421,020 KB` RSS
  - `JSP000475.Sieve`: `2.62s`, `3,107,708 KB` RSS
  - `JSP000475.Main`: `2.32s`, `3,391,892 KB` RSS
  - `verification.SemanticBridge`: `2.03s`, `3,376,616 KB` RSS
  - `Solution`: `2.09s`, `3,376,608 KB` RSS
  *(Umbrella `JSP000475.lean` declares zero constants — only `public import JSP000475.Main` — and passes `--trust=0 -DwarningAsError=true`.)*
- **Kernel 2 (`con-ron --verified --jobs=8`)**: **PASS** — exit `0`, **`11.26s`**, peak RSS **`1,122,692 KB` (~1.07 GiB)**, **`con-ron: accepted 43165 declarations (--verified)`**.
- **Kernel 3 (`nanoda_bin 0.4.17`)**: **PASS** — exit `0`, **`14.21s`**, peak RSS **`329,768 KB` (~322 MiB)** (`nat_extension: true`, `string_extension: true`, `unpermitted_axiom_hard_error: true`, `permitted_axioms: ["propext", "Classical.choice", "Quot.sound"]`; `print_success_message` left at default `false`, so no declaration-count line was printed).

## Verified Declarations (3/3 Present in Export)

1. `Erdos586.erdos_586`
2. `JSP000475Audit.ambient_erdos_586_pure_mathlib`
3. `JSP000475Palomar.ambient_erdos_586_pure_mathlib`

## Raw External Kernel Outputs

```text
con-ron: 1 inductive blocks modelled in-process: Lean.Syntax (30 generated records, checked by the fold as declarations and not counted as records of the file)
con-ron: accepted 43165 declarations (--verified)
con_ron_time=11.26s rss=1122692KB
```

```text
nanoda_time=14.21s rss=329768KB
(exit code 0)
```
