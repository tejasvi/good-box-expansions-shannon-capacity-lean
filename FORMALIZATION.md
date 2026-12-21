# FORMALIZATION.md: Lean 4 formalization of "Higher-arity good-box expansions, strict right-monotonicity on circle and fraction graphs, and perturbed P₀-lattices for Shannon capacity"

This file is the inventory of the Lean 4 formalization accompanying the paper above (Tejasvi Singh Tomar, 2026;
Zenodo 10.5281/zenodo.25447052, concept 10.5281/zenodo.25447051; aiXiv 2612.07814; Hexagon 2612.04819). Line
numbers in the table below refer to the paper's `main.tex`. The Lean project is the folder `lean/`; paths
below are relative to `lean/`.

## 1. Summary
- **Formalized:** all twenty-one numbered theorems, lemmas, propositions, and corollaries of Sections 2–6, plus five
  additional certified bounds, remarks, and inline comparison theorems (twenty-eight theorems in total, including two
  strengthened forms of the decreasing-sequence remark of Corollary 3.6):
  - Section 2: Lemma 2.2 (`lem:comp`), Proposition 2.3 (`prop:psi-mt`), Theorem 2.4 (`thm:zhu-main`, all four
    parts including exact `d_7 = 18` and kernel-certified rational bounds `g_n^{(2)}(1) < (9/10) r_n` for `n ≥ 121`
    and `d_n ≤ (9374870000731/10610272491227) r_n < 0.8836 r_n` for `n ≥ 3000`), Corollary 2.5 (`cor:zhu-excess`,
    including `n ≥ 3000` excess `> 2^{0.116 r_n}`), and Remark 2.6 (`rem:zhu-limits`, `d_n > r_n / 2` and tight
    slope `2t/(t − 1)`);
  - Section 3: Lemma 3.2 (`lem:bracelet-lift`), Remark 3.3 (`rem:lx`, Luo–Xu diameter Ramsey bound `L_r(d) ≥ n`),
    Lemma 3.4 (`lem:torus-emb`), Theorem 3.5 (`thm:finite-power`), Corollary 3.6 (`cor:strict-attained` plus
    Lovász's `Θ(C_5) = √5` and decreasing rational sequences `r_j ↘ a/b` from right-continuity), Corollary 3.7
    (`cor:dichotomy`), Corollary 3.8 (`cor:closed-nonattain`), and Proposition 3.9 (`prop:c5-line`);
  - Section 4: Lemma 4.2 (`lem:kary-link`), Lemma 4.3 (`lem:kary-down`), Proposition 4.5 (`prop:kary-exp`), and
    Theorem 4.6 (`thm:kary-main`, all three parts including both explicit two-sided bounds on `log F_k(m)`);
  - Section 5: Lemma 5.1 (`lem:p0-crit`), Theorem 5.2 (`thm:bpz-pert`, including all `2^d` principal minors),
    Corollary 5.3 (`cor:bpz-conj`), and both inline `[BPZ25, Theorem 1.7]` comparison theorems (after Theorem 4.6
    and Corollary 5.3);
  - Section 6: Lemma 6.1 (`lem:tm-lex`), Theorem 6.2 (`thm:tm-group`), and Corollary 6.3 (`cor:tm-thresh`).
- **Not formalized:** Remark 6.4 (external CaDiCaL SAT solver search), the paper's numerical tables (Tables 1 and
  2), and the inline small-parameter examples. See §4.
- **Axioms.** Every theorem depends only on `propext`, `Classical.choice`, and `Quot.sound`
  (`audit/AxiomsGoodBox.lean`). There is no `sorry`, no `axiom`, and no `native_decide`.
- **No extra axiom** is used anywhere in the formalization. Twenty-six of the twenty-eight theorems are completely
  self-contained proofs from Mathlib with no external named premise. The decreasing-sequence clause of Corollary 3.6 is
  formalized in three forms: `GoodBox.cor_strict_seq` (kept unchanged from version 2) takes the right-continuity of
  `q ↦ Θ(E_q)` on `ℚ_{≥ 2}` cited from [dBBZ24, Theorem 3.7] as an explicit hypothesis; `GoodBox.cor_strict_seq_int`
  proves the clause at every integer `k ≥ 2` with no hypothesis (it uses `Θ(E_{p/q}) ≤ p/q`,
  `GoodBox/ArcFoldCover.lean`); and `GoodBox.cor_strict_seq_52` proves the clause at `5/2` from right-continuity at
  `5/2` alone.

## 2. Theorem table
Definitions and statements `stmt_*` live in `GoodBox/Spec.lean` (Sections 2, 4, 5, 6), `GoodBox/Spec2.lean`
(Section 3), `GoodBox/Spec3.lean` (certified bounds, remarks, and comparison theorems) and `GoodBox/Spec4.lean` (the
strengthened decreasing-sequence clauses), with no proofs of the theorems. Proofs are assembled in `GoodBox/Main.lean`,
`GoodBox/Main2.lean` and `GoodBox/StrictSeqInt.lean` as `GoodBox.X : stmt_X`.

| Paper item | main.tex | Lean statement | Lean theorem | File |
|---|---|---|---|---|
| Lemma 2.2: composing a binary good box with a `1 → k` expansion yields a good box | 128–130 | `stmt_lem_comp` | `GoodBox.lem_comp` | `GoodBox/ZhuComp.lean` |
| Proposition 2.3: explicit `1 → (t + 2)` expansion `ψ_{m,t}` for all `t ≥ 2, m ≥ 1` | 144–150 | `stmt_prop_psi_mt` | `GoodBox.prop_psi_mt` | `GoodBox/ZhuExp.lean` |
| Theorem 2.4: `B(n^{d_n})` good, `α`, `Θ`, `R_hom` bounds, `d_n < r_n` (`n = 7, n ≥ 9`), `d_n ≤ (1 − 692/117507) r_n` (`n ≥ 26`), and general Abel-summation certificate | 215–229 | `stmt_thm_zhu_main` | `GoodBox.thm_zhu_main` | `GoodBox/ZhuRec.lean`, `ZhuMain.lean`, `GoodBox/Main.lean` |
| Corollary 2.5: `e(d)/e(r) > 2^{r−d}` (`2 ≤ d < r`), capacity excess gain `> 2^{r_n − d_n}` (`n = 7, n ≥ 9`) and `> 2^{r_n/170}` (`n ≥ 26`) | 265–271 | `stmt_cor_zhu_excess` | `GoodBox.cor_zhu_excess` | `GoodBox/ZhuExcess.lean`, `GoodBox/Main.lean` |
| Lemma 3.2 (bracelet lifting): every binary good box `B(n_1, …, n_d)` lifts to a rooted `d`-edge-coloring of `K_{M^d+1}` into `B_{M, n_i}` for every `M ≥ 2`, giving `α(∏ B_{M, n_i}ᶜ) ≥ M^d + 1` | 339–344 | `stmt_lem_bracelet_lift` | `GoodBox.lem_bracelet_lift` | `GoodBox/BraceletLift.lean` |
| Lemma 3.4 (torus embedding): bracelet homomorphisms from `B_{M, n}` into `((E_{x'}^o)^{\boxtimes m})ᶜ`, `((E_{x'}^c)^{\boxtimes m})ᶜ`, and `(E_{p/q}^{\boxtimes m})ᶜ` | 366–373 | `stmt_lem_torus_emb` | `GoodBox.lem_torus_emb` | `GoodBox/TorusEmbAux.lean`, `TorusEmb.lean` |
| Theorem 3.5: finite-power strict increase on `E_{x'}^o`, `E_{p/q}`, and `E_{x'}^c` from any good box `B(n^D)` / `B(n_c^D)` | 400–407 | `stmt_thm_finite_power` | `GoodBox.thm_finite_power` | `GoodBox/CircleCover.lean`, `FinitePower.lean`, `GoodBox/Main.lean` |
| Corollary 3.6: `Θ(E_{x'}^o) > Θ(E_x^o)` at every finitely attained point `x ≥ 2`, plus `Θ(E_{p/q}) > k` (`p/q > k ≥ 2`) and `Θ(E_{p/q}) > √5` (`p/q > 5/2`) | 415–417 | `stmt_cor_strict_attained` | `GoodBox.cor_strict_attained` | `GoodBox/CircleCors.lean`, `GoodBox/Main.lean` |
| Corollary 3.7: on any constancy interval `[x, x + δ]` of `y ↦ Θ(E_y^o)`, no `y ∈ [x, x + δ)` attains `Θ` at a finite power | 423–425 | `stmt_cor_dichotomy` | `GoodBox.cor_dichotomy` | `GoodBox/CircleCors.lean`, `GoodBox/Main.lean` |
| Corollary 3.8: for every `x > 2`, `Θ(E_x^c)` is never attained at any finite power; sharp at `x = 2` (`α(E_2^c) = Θ(E_2^c) = 1`) | 431–437 | `stmt_cor_closed_nonattain` | `GoodBox.cor_closed_nonattain` | `GoodBox/CircleCors.lean`, `GoodBox/Main.lean` |
| Proposition 3.9: `C_{5n+1}^4` and `B_{5, n}` embed into `(E_{(5n+1)/(2n)}^{\boxtimes 2})ᶜ`, giving `α(E_{(5n+1)/(2n)}^{\boxtimes 2D}) ≥ 5^D + 1` and `Θ > √5` | 445–451 | `stmt_prop_c5_line` | `GoodBox.prop_c5_line` | `GoodBox/C5Line.lean`, `GoodBox/Main.lean` |
| Lemma 4.2: every `k`-good box `B_k(n_1, …, n_d)` yields `α(∏ E_{(kn_i+1)/n_i}) ≥ k^d + 1` | 475–481 | `stmt_lem_kary_link` | `GoodBox.lem_kary_link` | `GoodBox/KaryLink.lean` |
| Lemma 4.3: downward closure of `k`-good boxes (`1 ≤ m_i ≤ n_i`) | 493–495 | `stmt_lem_kary_down` | `GoodBox.lem_kary_down` | `GoodBox/KaryLink.lean` |
| Proposition 4.5: `ψ(s, j) = (s + kj, ks − j)` is a `k`-ary `(m; m + k − 1, km)`-expansion | 516–522 | `stmt_prop_kary_exp` | `GoodBox.prop_kary_exp` | `GoodBox/KaryExp.lean` |
| Theorem 4.6: `B_k(n^{d_n^{(k)}})` is `k`-good with `d_n^{(k)} = F_k(⌈(n−1)/(k−1)⌉)`, capacity bound `> k`, and explicit upper and lower bounds on `log F_k(m)` | 537–554 | `stmt_thm_kary_main` | `GoodBox.thm_kary_main` | `GoodBox/KaryBounds.lean`, `KaryMain.lean` |
| Lemma 5.1: `P_0`-matrix lattice criterion (`AB = p I_d`, `det B = p`, `A − q I_d` a `P_0`-matrix ⇒ `λ_∞(L(A)) ≥ q` and `α_grp(E_{p/q}^{\boxtimes d}) ≥ p`) | 606–608 | `stmt_lem_p0_crit` | `GoodBox.lem_p0_crit` | `GoodBox/BPZIndex.lean`, `BPZCrit.lean` |
| Theorem 5.2: 5-parameter BPZ perturbation (`det B' = p'`, `A' B' = p' I_d`, closed-form formulas for all `2^d` principal minors of `X'`, `λ_∞(L(A')) = q'`, and `α_grp ≥ p'`) | 636–656 | `stmt_thm_bpz_pert` | `GoodBox.thm_bpz_pert` | `GoodBox/BPZPoly.lean`, `BPZInv.lean`, `BPZMinors.lean`, `BPZMain.lean` |
| Corollary 5.3: resolution of both Buys–Polak–Zuiddam perturbation conjectures for all `d ≥ 3` and `ℓ ≥ 1` (`(k, b, r, t) = (ℓ, 2, 1, 1)`) | 691–693 | `stmt_cor_bpz_conj` | `GoodBox.cor_bpz_conj` | `GoodBox/BPZMain.lean` |
| Lemma 6.1: lexicographic extremality of `U_k = (u_k ū_k)^∞` among anti-periodic bi-infinite binary words | 713–719 | `stmt_lem_tm_lex` | `GoodBox.lem_tm_lex` | `GoodBox/TMBasic.lean`, `TMLex.lean` |
| Theorem 6.2: `\|G_{2^k}\| = 2^{2^k} + 1`, exact `L_∞` minimum distance `T_k + 1`, `Θ_grp > 2`, and strict monotonicity `λ_k = (T_k + 1)/(2^{2^k} + 1) ↑ τ_TM` | 735–751 | `stmt_thm_tm_group` | `GoodBox.thm_tm_group` | `GoodBox/TMLam.lean`, `TMReal.lean`, `TMGroup.lean` |
| Corollary 6.3: for every rational `p/q > 1/τ_TM`, there exist `k ≥ 1` and `a/b = p/q` with `α_grp(E_{a/b}^{\boxtimes 2^k}) ≥ 2^{2^k} + 1` and `Θ_grp(E_{a/b}) > 2` | 767–773 | `stmt_cor_tm_thresh` | `GoodBox.cor_tm_thresh` | `GoodBox/TMGroup.lean` |
| Theorem 2.4(4) concrete bounds & Corollary 2.5 (`n ≥ 3000`): exact `d_7 = 18`, `g_n^{(2)}(1) < (9/10) r_n` (`n ≥ 121`), `d_n ≤ (9374870000731/10610272491227) r_n < 0.8836 r_n` and excess `> 2^{0.116 r_n}` (`n ≥ 3000`) | 224–228, 270 | `stmt_thm_zhu_concrete` | `GoodBox.thm_zhu_concrete` | `GoodBox/ZhuReg.lean`, `ZhuCert.lean` |
| Remark 2.6: `g_n(a) ≥ f_{n+1}(a + 1)`, `d_n > r_n / 2` (`n ≥ 2`), and tight asymptotic slope `(t − 1) c ≤ 2tm + t(t − 2)` of `c(m, t)` within the shift ansatz | 309–317 | `stmt_rem_zhu_limits` | `GoodBox.rem_zhu_limits` | `GoodBox/ZhuRem.lean` |
| Remark 3.3 (Luo–Xu diameter Ramsey bound `L_r(d) ≥ n`): for every good box `B(n^d)` and `r ≥ 2`, `K_{r^d+1}` admits a `d`-edge-coloring in which every non-`r`-colorable monochromatic subgraph `H` on any vertex subset `S` is disconnected or has two vertices at walk distance `≥ n` | 360–362 | `stmt_rem_lx` | `GoodBox.rem_lx` | `GoodBox/RemLX.lean` |
| Corollary 3.6, decreasing rational sequence: given right-continuity of `q ↦ Θ(E_q)` on `ℚ_{≥ 2}`, strictly decreasing sequences `r_j ↘ k` (`k ≥ 2`) and `r_j ↘ 5/2` along which `Θ(E_{r_j})` strictly decreases (proving Lovász's `Θ(C_5) = √5`) | 415–421 | `stmt_cor_strict_seq` | `GoodBox.cor_strict_seq` | `GoodBox/CorStrictSeq.lean` |
| Corollary 3.6, decreasing rational sequences `r_j ↘ k` for every integer `k ≥ 2`, with no premise (right-continuity at the integers from `k ≤ Θ(E_q) ≤ q`) | 415–421 | `stmt_cor_strict_seq_int` | `GoodBox.cor_strict_seq_int` | `GoodBox/ArcFoldCover.lean`, `GoodBox/StrictSeqInt.lean` |
| Corollary 3.6, decreasing rational sequence `r_j ↘ 5/2`, from right-continuity of `q ↦ Θ(E_q)` at `5/2` only | 415–421 | `stmt_cor_strict_seq_52` | `GoodBox.cor_strict_seq_52` | `GoodBox/StrictSeqInt.lean` |
| `[BPZ25, Theorem 1.7]` comparison theorems: no `[BPZ25, Thm 1.7]` tuple exceeds `M` on `(M, M + δ)` for `(M, δ) ∈ {(2, 1/2), (3, 1/4), (4, 1/4)}`, and `α_grp(E_{247/38}^{\boxtimes 3}) ≥ 247` (`247/38 = 13/2`) strictly exceeds every `[BPZ25, Thm 1.7]` bound `p^{1/n} ≤ 245^{1/3}` at `p/q ≤ 13/2` | 577, 695 | `stmt_bpz_thm17_gaps` | `GoodBox.bpz_thm17_gaps` | `GoodBox/BPZGapsPart1.lean`, `BPZGaps.lean` |

## 3. Encoding choices
- **Graphs and strong products (`GoodBox/Spec.lean`):** `strongProdFam` defines `G_0 ⊠ ⋯ ⊠ G_{d-1}` on
  `∀ i : Fin d, V i`, and `strongPow G d` is `strongProdFam (fun _ => G)`. `indepNum G` is the supremum of
  cardinalities of finite independent sets (covering both finite fraction graphs and infinite circle graphs), and
  `shannonCap G` is `sSup {((indepNum (strongPow G d) : ℝ)) ^ (1 / d) | 1 ≤ d}`. `subgrpIndepNum` and
  `subgrpShannonCap` restrict to finite `AddSubgroup`s of an additive abelian group.
- **Fraction and circle graphs (`GoodBox/Spec.lean`, `Spec2.lean`):** `circDist p u v = min (u - v).val (v - u).val`
  on `ZMod p`; `fracGraph p q` has adjacency `u ≠ v ∧ circDist p u v < q`; `oddCycleComp n` is the complement of
  `C_{2n+1}` on `ZMod (2n + 1)` (isomorphic to `fracGraph (2n + 1) n` via `u ↦ n • u`). The circle `𝕋 = ℝ/ℤ` is
  Mathlib's `Circle := AddCircle (1 : ℝ)`, whose metric `dist u v` equals `min_{z ∈ ℤ} |u − v − z| ∈ [0, 1/2]`.
  `openCircleGraph x` and `closedCircleGraph x` use `dist u v < 1 / x` and `dist u v ≤ 1 / x`.
- **Homomorphism Ramsey lower bound:** `HasOddCycleFreeColoring d n N` states that `K_N` admits a symmetric
  `d`-edge-coloring in which no color class admits a graph homomorphism from `C_{2n−1}`, directly encoding
  `R_hom^d(C_{2n−1}) ≥ N + 1`.
- **Good boxes and recurrences:** `IsKGoodBox k ns` encodes Definition 4.1 (`kBox`, `kBdry1`, `kBdry`, `kSim1`,
  `kSim`), and binary good boxes `IsGoodBox ns` are `IsKGoodBox 2 ns` (which reduces verbatim to §2). Ceiling
  divisions `⌈(n − 1)/(k − 1)⌉` and `⌈(m − 1)/k⌉` are encoded in `ℕ` as `(n − 1 + (k − 1) − 1) / (k − 1)` and
  `(m − 1 + k − 1) / k`. `redD n = gRec n 1` and `gRec2 n 1` are defined by terminating well-founded recursion.
- **Bracelets (`GoodBox/Spec2.lean`):** `BraceletVert M n` is an inductive type with `.root`, `.even : Fin n`,
  and `.odd : Fin n → Fin (M − 1)` (cardinality `M n + 1`), with adjacency matching Definition 3.1.
- **`P_0`-matrices and lattices (`GoodBox/Spec.lean`):** `IsP0Matrix M` checks `0 ≤ det(M_S)` for every
  `S : Finset (Fin d)`. On `Fin d → ℝ`, Mathlib's product norm `‖v‖` is the `L_∞` norm `max_i |v i|`;
  `LatticeMinDistGe A q` and `LatticeMinDistEq A q` encode `λ_∞(L(A)) ≥ q` and `λ_∞(L(A)) = q`. Indices `1, …, d`
  are shifted to `0, …, d − 1 : Fin d` in `bpzBMat`, `bpzXMat`, `bpzAMat`, with `bpzPdivA = p' / a` expressed
  without division for `d ≥ 3`.
- **Thue–Morse (`GoodBox/Spec.lean`):** `tmBit n := ((Nat.digits 2 n).sum % 2 = 1)`, `tmConst` is `∑'_n t_n
  2^{-(n+1)}`, `tmVal k` is `T_k`, `tmWord k` is `(u_k ū_k)^∞` on `ℤ` via `Int.emod` (nonnegative modulo
  `2 · 2^k` for all `i : ℤ`), `rayLexLe` is `≤_lex` on right-infinite rays, and `tmSubgrp k` is
  `AddSubgroup.zmultiples (fun j => (2^j : ZMod (2^{2^k} + 1)))`.
- **Certified bounds, remarks, and comparisons (`GoodBox/Spec3.lean`):** `stmt_rem_lx` quantifies over arbitrary
  vertex subsets `S : Set (Fin (r ^ d + 1))` and subgraphs `H : SimpleGraph S` (avoiding spanning-subgraph
  trivialization); `stmt_cor_strict_seq` quantifies over any right-continuous function `Θ : ℚ → ℝ` agreeing with
  `shannonCap (fracGraph q.num.toNat q.den)` on `ℚ_{≥ 2}`; `bpz17Den`, `bpz17A`, `bpz17NumP`, `bpz17NumQ` encode
  the exact `[BPZ25, Theorem 1.7]` rational pair `(p, q)` for `(n, k, b, r, s)`.

- **Strengthened decreasing-sequence clauses (`GoodBox/Spec4.lean`):** `stmt_cor_strict_seq_int` and
  `stmt_cor_strict_seq_52` write `Θ(E_q)` directly as `shannonCap (fracGraph q.num.toNat q.den)`, which is equivalent to
  the form of `stmt_cor_strict_seq` because `Θ` is evaluated only at rationals `≥ 2`.

## 4. Not formalized
- Remark 6.4 (external CaDiCaL SAT solver search for prime-order cyclic subgroups).
- The numerical tables (Tables 1 and 2) and inline small-parameter examples (all general theorems and certified
  bounds they illustrate are formalized).

## 5. Proof notes
- **Section 2 (`GoodBox/Zhu*.lean`):** `ZhuComp` proves Lemma 2.2 by lifting a skeleton along `ψ`; `ZhuExp` proves
  Proposition 2.3 by encoding `Fin (2^{t+1})` as `(b, ε)` and analyzing the walk `Δ_r = B'_r − B_r` in Cases A
  and B1–B3; `ZhuRec`/`ZhuMain` prove Theorem 2.4 parts (1)–(3) (including the `C_{2n−1} ↛ C_{2n+1}` parity
  obstruction for `HasOddCycleFreeColoring` and the leaf-sum inequality `r_n ≤ r_M f_n(M)` at `M = 24, 26`) and
  the Abel summation certificate; `ZhuExcess` proves Corollary 2.5 via Bernoulli's inequality and `(1 + y)^d ≤ e^u`.
- **Section 3 (`GoodBox/BraceletLift.lean`, `TorusEmb*.lean`, `C5Line.lean`, `CircleCover.lean`,
  `FinitePower.lean`, `CircleCors.lean`):** `BraceletLift` indexes skeletons by parity vectors in `Fin d → Bool`
  and encodes `Option (Fin d → Fin M)` into `Fin (M^d + 1)`; `TorusEmbAux`/`TorusEmb` lift `v_1 − v_0` into
  `[-1/2, 1/2]^m` on `AddCircle 1` and into centered integer representatives on `ZMod a` (with quotient map
  `ρ(y) = ⌊y / L⌋`); `C5Line` verifies `d = 1, 2, 3, 4` for `s ↦ (sn, 2sn)` and embeds `B_{5, n}` into
  `C_{5n+1}^4`; `CircleCover` proves the `⌈x⌉`-arc clique-cover bound and the cohomomorphism `Circle → ZMod p`;
  `FinitePower` and `CircleCors` prove Theorem 3.5 and Corollaries 3.6–3.8 (using the `5`-point `C_5^2`
  independent set for `5/2` and the minimum pairwise distance `δ > 1/x` for `E_x^c`).
- **Section 4 (`GoodBox/Kary*.lean`):** `KaryLink` proves Lemma 4.2 via `ι_n(x) = (-nx) mod (kn + 1)` and Lemma
  4.3 via coordinate truncation `τ`; `KaryExp` proves Proposition 4.5 directly by residue case analysis;
  `KaryBounds` proves both explicit logarithmic bounds on `karyF k m` (iterating `⌈m / k^j⌉` and
  `⌈(1 − α) m_s / k⌉`); `KaryMain` proves the `Δ_m = g_L` recurrence identity `f_n^{(k)}(1) = F_k(m)` and
  assembles Theorem 4.6.
- **Section 5 (`GoodBox/BPZ*.lean`):** `BPZIndex` proves `Nat.card ((Fin d → ℤ) ⧸ colSubgrp B) = B.det.natAbs`
  by integer column reduction; `BPZCrit` proves the diagonal-perturbation determinant expansion, the `P_0`
  sign-reversal property, and Lemma 5.1; `BPZPoly`/`BPZInv` lift `(A', B', Q, M)` to `Polynomial ℤ` in the
  indeterminate `k`, cancel `det(Q) ≠ 0` in `Polynomial ℤ` (covering `k = 0` without rational functions), and
  evaluate at `k`; `BPZMinors` evaluates all `2^d` principal minors directly via Leibniz cycle covers of the
  three simple directed cycles of `X'`; `BPZMain` verifies `‖A' e_0‖ = q'` and proves Theorem 5.2 and
  Corollary 5.3.
- **Section 6 (`GoodBox/TM*.lean`):** `TMBasic`/`TMLex` prove the Thue–Morse substitution identities and Lemma 6.1
  by induction on `k` (ruling out `000`, `111`, `11(01)^m 1`, `00(10)^m 0` and factoring through `μ`); `TMLam`
  proves `T_{k+1} = (T_k + 1)(2^{2^k} − 1)`, strict increase of `λ_k`, and `λ_k → τ_TM`; `TMReal`/`TMGroup`
  link `0.σ^j(W)` to `(2^j u mod N_k) / N_k`, prove Theorem 6.2, and transport `G_{2^k}` via `x ↦ px` for
  Corollary 6.3.
- **Certified bounds, remarks, and comparisons (`GoodBox/ZhuRem.lean`, `ZhuReg.lean`, `ZhuCert.lean`,
  `RemLX.lean`, `CorStrictSeq.lean`, `BPZGaps*.lean`):** `ZhuRem` proves Remark 2.6 by downward induction and
  step chaining; `ZhuReg`/`ZhuCert` implement a base-`B` shifting-register arithmetic engine with proved soundness
  invariants and verify exact `redD 7 = 18`, the `[121, 259]` DP sweep, and the exact Abel-summation certificates
  at `M = 260` (`< 9/10`) and `M = 3000` (`9374870000731 / 10610272491227 < 0.8836`) by pure kernel `rfl`
  (without `native_decide`); `RemLX` proves Remark 3.3 via an explicit `r`-coloring of any bead-deleted bracelet
  graph and walk projection onto `C_{2n+1}`; `CorStrictSeq` gives a self-contained proof of Lovász's
  `Θ(C_5) = √5` via an explicit `ℝ³` umbrella and tensor-power Bessel inequality, then extracts `r_j ↘ a`;
  `BPZGapsPart1`/`BPZGaps` prove Part 1 algebraically and reduce Part 2 at `p/q ≤ 13/2` with `p^{1/n} > 6` to
  the `23` tuples with `k b^{n-1} + s = 6` (`2 ≤ n ≤ 4`), verified by kernel `decide`.

## 6. Checks and audits
- **Build:** the project is set up to build with `lake build` (default target `GoodBox`). The verification of this
  release compiled every module from source with `lean` in dependency order, into an empty build directory, with
  Lean 4 v4.35.0, the lakefile's options, and Mathlib v4.35.0 (pinned in `lean-toolchain` and
  `lake-manifest.json`); `lake` itself was not run in that check.
- **Axioms:** `audit/AxiomsGoodBox.lean` (e.g. `lake env lean audit/AxiomsGoodBox.lean`) prints the axioms of all
  twenty-eight theorems and checks, by `example`, that each proves its statement.
- **Audits:** independent reviews compared every statement with the paper (all twenty-eight faithful; the encoding
  notes are in §3) and checked every proof, the composition of the final theorems, and their axioms.
