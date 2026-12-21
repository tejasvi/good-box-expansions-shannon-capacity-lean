# Lean 4 formalization of "Higher-arity good-box expansions, strict right-monotonicity on circle and fraction graphs, and perturbed P₀-lattices for Shannon capacity"

**License:** Apache-2.0 (see `LICENSE`).

This folder contains a Lean 4 formalization of all twenty-one numbered theorems, lemmas, propositions, and corollaries,
plus five additional certified bounds, remarks, and comparison theorems (twenty-eight theorems in total, including two
strengthened forms of the decreasing-sequence remark of Corollary 3.6) of the paper above (Tejasvi Singh Tomar, 2026;
Zenodo 10.5281/zenodo.25447052, concept 10.5281/zenodo.25447051; aiXiv 2612.07814; Hexagon 2612.04819). Every proof uses
**no extra axiom**, no `sorry`, no `axiom`, and no `native_decide` — depending only on `propext`, `Classical.choice`,
and `Quot.sound` (the decreasing-sequence remark of Corollary 3.6, `GoodBox.cor_strict_seq`, takes right-continuity of
`q ↦ Θ(E_q)` on `ℚ_{≥ 2}` from [dBBZ24, Theorem 3.7] as a named premise; its strengthened forms need no premise at the
integers `k ≥ 2` (`GoodBox.cor_strict_seq_int`) and, at `5/2`, only right-continuity at `5/2` itself
(`GoodBox.cor_strict_seq_52`); every other theorem uses no external named premise).

**Changes from version 2:** the decreasing-sequence clause of Corollary 3.6 is now proved without the [dBBZ24, Theorem
3.7] premise at every integer `k ≥ 2` (`GoodBox.cor_strict_seq_int`, from the bound `Θ(E_{p/q}) ≤ p/q` of a `q`-fold
clique cover), and at `5/2` it now assumes right-continuity of `q ↦ Θ(E_q)` at `5/2` only (`GoodBox.cor_strict_seq_52`);
the original statement `GoodBox.cor_strict_seq`, which assumes right-continuity on `ℚ_{≥ 2}`, is kept unchanged. The
docstring citations of Corollary 3.6 now give its lines 415–421 of the paper's source.

The formalized results are:
- **Section 2 (higher-arity good-box expansions and doubly-exponential improvement over Zhu):**
  Lemma 2.2 (expansion composition), Proposition 2.3 (explicit `1 → (t + 2)` expansion `ψ_{m,t}` for all `t ≥ 2`
  and `m ≥ 1`), Theorem 2.4 (goodness of `B(n^{d_n})`, capacity and multicolor homomorphism Ramsey bounds,
  strict improvement `d_n < r_n` for `n = 7` and `n ≥ 9`, elementary constant-fraction reduction
  `d_n ≤ (1 − 692/117507) r_n` for `n ≥ 26`, the general Abel-summation certificate, exact `d_7 = 18`, and the
  kernel-certified rational bounds `g_n^{(2)}(1) < (9/10) r_n` for all `n ≥ 121` and
  `d_n ≤ (9374870000731/10610272491227) r_n < 0.8836 r_n` for all `n ≥ 3000`), Corollary 2.5 (doubly-exponential
  gain `e(d)/e(r) > 2^{r − d}`, `> 2^{r_n / 170}` for `n ≥ 26`, and `> 2^{0.116 r_n}` for `n ≥ 3000`), and
  Remark 2.6 (`d_n > r_n / 2` for `n ≥ 2` and tight asymptotic slope `2t/(t − 1)`);
- **Section 3 (bracelet lifting and strict monotonicity from the right on circle and fraction graphs):**
  Lemma 3.2 (bracelet lifting from binary good boxes to `B_{M, n_i}` for every `M ≥ 2`), Lemma 3.4 (bracelet
  embedding by shifts on `𝕋^m` into open circle, closed circle, and finite fraction graphs), Theorem 3.5
  (finite-power strict increase on `E_x^o`, `E_{p/q}`, and `E_x^c`), Remark 3.3 (Luo–Xu diameter Ramsey bound
  `L_r(d) ≥ n` for every `r ≥ 2`), Corollary 3.6 (strict right-monotonicity at every point where `Θ` is attained
  at a finite power, including all integers `k ≥ 2` and `5/2`, plus Lovász's `Θ(C_5) = √5` and decreasing rational
  sequences `r_j ↘ a/b` from right-continuity, needed only at `5/2`), Corollary 3.7
  (constancy-interval dichotomy), Corollary 3.8 (non-attainment for closed circle graphs `E_x^c` for all `x > 2`,
  sharp at `x = 2`), and Proposition 3.9 (factor-of-5 cyclic-subgroup sharpening near `C_5`);
- **Section 4 (`k`-ary good boxes and super-polynomial dimension reduction at all integers `k ≥ 2`):**
  Lemma 4.2 (`k`-good box to strong product of `E_{(kn_i+1)/n_i}`), Lemma 4.3 (downward closure), Proposition 4.5
  (explicit `k`-ary `(m; m + k − 1, km)`-expansion), and Theorem 4.6 (dimension `d_n^{(k)} = F_k(⌈(n−1)/(k−1)⌉)`
  and both explicit two-sided bounds on `log F_k(m)`);
- **Section 5 (resolution of the Buys–Polak–Zuiddam `P_0`-matrix perturbation conjectures):**
  Lemma 5.1 (`P_0`-matrix lattice criterion for subgroup capacity), Theorem 5.2 (5-parameter family: exact
  `det(B') = p'`, `A' B' = p' I_d`, closed-form formulas for all `2^d` principal minors of `X'`, `λ_∞(L(A')) = q'`,
  and `α_grp(E_{p'/q'}^{\boxtimes d}) ≥ p'`), Corollary 5.3 (both BPZ perturbation conjectures for all `d ≥ 3` and
  `ℓ ≥ 1`), and both inline `[BPZ25, Theorem 1.7]` comparison theorems (after Theorem 4.6 and Corollary 5.3);
- **Section 6 (Thue–Morse subgroup capacity threshold below `5/2`):**
  Lemma 6.1 (lexicographic extremality of `U_k` among anti-periodic bi-infinite binary words), Theorem 6.2
  (exact order `2^{2^k} + 1` and `L_∞` minimum distance `T_k + 1` of the doubling-orbit cyclic subgroup `G_{2^k}`,
  plus strict monotonicity `λ_k ↑ τ_TM`), and Corollary 6.3 (`α_grp > 2^{2^k}` and `Θ_grp > 2` for every
  rational `p/q > 1/τ_TM`).

Not formalized are Remark 6.4 (external CaDiCaL SAT solver search), the paper's numerical tables (Tables 1 and 2),
and the inline small-parameter examples. The full inventory is **`FORMALIZATION.md`**.

## Layout
- `lean/GoodBox/Spec.lean`, `Spec2.lean`, `Spec3.lean`, `Spec4.lean`: definitions and the statements `stmt_*` (no
  proofs).
- `lean/GoodBox/ZhuComp.lean`, `ZhuExp.lean`, `ZhuRec.lean`, `ZhuMain.lean`, `ZhuExcess.lean`, `ZhuRem.lean`,
  `ZhuReg.lean`, `ZhuCert.lean`: Section 2 (Lemma 2.2, Proposition 2.3, Theorem 2.4 incl. certified concrete
  bounds, Corollary 2.5 incl. `n ≥ 3000`, Remark 2.6).
- `lean/GoodBox/BraceletLift.lean`, `TorusEmbAux.lean`, `TorusEmb.lean`, `C5Line.lean`, `CircleCover.lean`,
  `FinitePower.lean`, `CircleCors.lean`, `RemLX.lean`, `CorStrictSeq.lean`, `ArcFoldCover.lean`, `StrictSeqInt.lean`:
  Section 3 (Lemmas 3.2 and 3.4, Remark 3.3, Theorem 3.5, Corollaries 3.6–3.8 incl. Lovász `Θ(C_5) = √5` and decreasing
  sequences, Proposition 3.9).
- `lean/GoodBox/KaryLink.lean`, `KaryExp.lean`, `KaryBounds.lean`, `KaryMain.lean`: Section 4 (Lemmas 4.2 and
  4.3, Proposition 4.5, Theorem 4.6).
- `lean/GoodBox/BPZIndex.lean`, `BPZCrit.lean`, `BPZPoly.lean`, `BPZInv.lean`, `BPZMinors.lean`, `BPZMain.lean`,
  `BPZGapsPart1.lean`, `BPZGaps.lean`: Section 5 (Lemma 5.1, Theorem 5.2, Corollary 5.3, and both `[BPZ25,
  Theorem 1.7]` comparison theorems).
- `lean/GoodBox/TMBasic.lean`, `TMLex.lean`, `TMLam.lean`, `TMReal.lean`, `TMGroup.lean`: Section 6 (Lemma 6.1,
  Theorem 6.2, Corollary 6.3).
- `lean/GoodBox/Main.lean`, `Main2.lean` (imported by the root `lean/GoodBox.lean`): assemble twenty-six theorems;
  `StrictSeqInt.lean` (also imported by the root) proves the other two.
- `lean/audit/AxiomsGoodBox.lean`: `#print axioms` and identity `example` checks for all twenty-eight theorems.

## Build and verify
- Toolchain: Lean 4 v4.35.0 and Mathlib v4.35.0 (`lean/lean-toolchain`, `lean/lake-manifest.json`).
- Build: `cd lean && lake exe cache get && lake build`.
- Verify: `lake env lean audit/AxiomsGoodBox.lean` (prints the axioms of each theorem).
- How this release was checked: every module was compiled from source with `lean` in dependency order
  (same toolchain, options, and pinned Mathlib), and `audit/AxiomsGoodBox.lean` was run; `lake` itself was not
  run in that check.
- Checksums: `sha256sum -c SHA256SUMS`.
