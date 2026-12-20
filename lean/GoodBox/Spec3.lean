import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import GoodBox.Spec
import GoodBox.Spec2

/-!
# Lean statements: Certified Abel-summation bounds (Theorem 2.4(4) & Corollary 2.5), Remarks 2.6 and 3.3,
# Corollary 3.6 decreasing rational sequence, and [BPZ25, Theorem 1.7] comparison theorems (no proofs)

Paper: "Higher-arity good-box expansions, strict right-monotonicity on circle and fraction graphs, and
perturbed P_0-lattices for Shannon capacity" (Tejasvi Singh Tomar, 2026; Zenodo 10.5281/zenodo.25447052),
Theorem 2.4(4) (`main.tex` l.225–228, 255–262), Corollary 2.5 (`n ≥ 3000`, l.270–271), Remark 2.6 (l.310–318),
Remark 3.3 (l.363–365), Corollary 3.6 decreasing sequence (l.418–424), and the [BPZ25, Theorem 1.7]
parameter-comparison proofs after Theorem 4.6 (l.582–583) and Corollary 5.3 (l.702–703).
-/

namespace GoodBox

/-- **Theorem 2.4(4) concrete rational bounds & Corollary 2.5 (`n ≥ 3000`)**, together with exact `redD 7 = 18`
(certified in exact rational arithmetic). -/
def stmt_thm_zhu_concrete : Prop :=
  redD 7 = 18 ∧
  (∀ n : ℕ, 121 ≤ n → (gRec2 n 1 : ℝ) < (9 : ℝ) / 10 * (zhuR n : ℝ)) ∧
  (∀ n : ℕ, 3000 ≤ n →
    (redD n : ℝ) ≤ (9374870000731 : ℝ) / 10610272491227 * (zhuR n : ℝ) ∧
    (redD n : ℝ) < (8836 : ℝ) / 10000 * (zhuR n : ℝ)) ∧
  (∀ n : ℕ, 3000 ≤ n →
    (2 : ℝ) ^ ((116 : ℝ) / 1000 * (zhuR n : ℝ)) <
      (shannonCap (oddCycleComp n) - 2) / capExcess (zhuR n))

/-- **Remark 2.6** (`rem:zhu-limits`, l.310–318): lower bound `g_n(a) ≥ f_{n+1}(a + 1)` (whence `d_n > r_n / 2`
for all `n ≥ 2`), and asymptotic slope tightness `2t / (t − 1)` of `c(m, t)` within the shift ansatz. -/
def stmt_rem_zhu_limits : Prop :=
  (∀ n a : ℕ, 1 ≤ n → 1 ≤ a → zhuF (n + 1) (a + 1) ≤ gRec n a) ∧
  (∀ n : ℕ, 2 ≤ n → zhuR n < 2 * redD n) ∧
  (∀ (t m c : ℕ) (w : ℕ → ℕ → ℕ), 2 ≤ t → 1 ≤ m →
    (∀ s B, 1 ≤ s → s < 2 * m → B < t → w (s + 1) (B + 1) ≤ w s B + 1) →
    (∀ s, 1 ≤ s → s < 2 * m → w s 0 ≤ w (s + 1) t) →
    (∀ s, 1 ≤ s → s ≤ 2 * m → w s 0 ≤ w s 1 + 1) →
    w 1 1 = 1 → w (2 * m) 0 = c →
    (t - 1) * c ≤ 2 * t * m + t * (t - 2))

/-- **Remark 3.3** (`rem:lx`, l.363–365): Luo–Xu diameter Ramsey lower bound `L_r(d) ≥ n` for every binary good
box `B(n^d)` and every `r ≥ 2`: there is a symmetric `d`-edge-coloring of `K_{r^d + 1}` such that every
monochromatic subgraph `H` (on any vertex subset `S ⊆ Fin (r^d + 1)`) that is not `r`-colorable is either
disconnected or has two vertices with no walk of length `< n`. -/
def stmt_rem_lx : Prop :=
  ∀ (r n d : ℕ), 2 ≤ r → 1 ≤ n → 1 ≤ d → IsGoodBox (fun _ : Fin d => n) →
    ∃ col : Fin (r ^ d + 1) → Fin (r ^ d + 1) → Fin d,
      (∀ u v, col u v = col v u) ∧
      ∀ (i : Fin d) (S : Set (Fin (r ^ d + 1))) (H : SimpleGraph S),
        (∀ u v : S, H.Adj u v → col u.1 v.1 = i) →
        ¬ Nonempty (H.Coloring (Fin r)) →
        ¬ H.Connected ∨ ∃ u v : S, ∀ p : H.Walk u v, n ≤ p.length

/-- **Corollary 3.6, decreasing sequence** (l.418–424): given right-continuity of `q ↦ Θ(E_q)` on `ℚ_{≥ 2}`
(cited from [dBBZ24, Theorem 3.7]), for every integer `k ≥ 2` and for `5/2` there exists a strictly decreasing
rational sequence `r_j ↘ a/b` along which `Θ(E_{r_j})` is strictly decreasing. -/
def stmt_cor_strict_seq : Prop :=
  ∀ (Θ : ℚ → ℝ),
    (∀ q : ℚ, (2 : ℚ) ≤ q → Θ q = shannonCap (fracGraph q.num.toNat q.den)) →
    (∀ a : ℚ, (2 : ℚ) ≤ a → ∀ ε > 0, ∃ δ > 0, ∀ q : ℚ, a < q → q < a + δ → |Θ q - Θ a| < ε) →
    (∀ k : ℕ, 2 ≤ k → ∃ r : ℕ → ℚ, StrictAnti r ∧ (∀ j, (k : ℚ) < r j) ∧
      Filter.Tendsto (fun j => (r j : ℝ)) Filter.atTop (nhds (k : ℝ)) ∧ StrictAnti (fun j => Θ (r j))) ∧
    (∃ r : ℕ → ℚ, StrictAnti r ∧ (∀ j, (5 : ℚ) / 2 < r j) ∧
      Filter.Tendsto (fun j => (r j : ℝ)) Filter.atTop (nhds ((5 : ℝ) / 2)) ∧ StrictAnti (fun j => Θ (r j)))

/-- Exact rational parameters `(p, q)` of [BPZ25, Theorem 1.7] for `(n, k, b, r, s)`. -/
def bpz17Den (n k b r : ℕ) : ℕ := r + k * b ^ n
def bpz17A (n k b r s : ℕ) : ℕ := k * b ^ n + s * b + r
def bpz17NumP (n k b r s : ℕ) : ℕ := s ^ n * r + k * (bpz17A n k b r s) ^ n
def bpz17NumQ (n k b r s : ℕ) : ℕ := s ^ (n - 1) * r + k * b * (bpz17A n k b r s) ^ (n - 1)

/-- **[BPZ25, Theorem 1.7] comparison theorems** (after Theorem 4.6, l.582–583, and after Corollary 5.3,
l.702–703):
1. For `M = 2` (`δ = 1/2`) and `M ∈ {3, 4}` (`δ = 1/4`), no `[BPZ25, Thm 1.7]` tuple with `p/q < M + δ` yields
   a lower bound `p^{1/n} > M`.
2. Our Corollary 5.3 instance `(d, l) = (3, 1)` gives `α_grp(E_{247/38}^{\boxtimes 3}) ≥ 247` (`247/38 = 13/2`),
   strictly exceeding every `[BPZ25, Thm 1.7]` lower bound `p^{1/n}` at `p/q ≤ 13/2` (global max `245^{1/3}`). -/
def stmt_bpz_thm17_gaps : Prop :=
  (∀ (M : ℕ) (δ : ℚ), ((M = 2 ∧ δ = 1 / 2) ∨ ((M = 3 ∨ M = 4) ∧ δ = 1 / 4)) →
    ∀ n k b r s : ℕ, 1 ≤ n → 1 ≤ k → 1 ≤ b → r ≤ b →
      ((bpz17NumP n k b r s : ℚ) / (bpz17NumQ n k b r s : ℚ) < (M : ℚ) + δ) →
      (bpz17NumP n k b r s : ℚ) / (bpz17Den n k b r : ℚ) ≤ (M : ℚ) ^ n) ∧
  (247 ≤ subgrpIndepNum (strongPow (fracGraph 247 38) 3) ∧
    ∀ n k b r s : ℕ, 1 ≤ n → 1 ≤ k → 1 ≤ b → r ≤ b →
      ((bpz17NumP n k b r s : ℚ) / (bpz17NumQ n k b r s : ℚ) ≤ (13 : ℚ) / 2) →
      (((bpz17NumP n k b r s : ℝ) / (bpz17Den n k b r : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) ≤
        (245 : ℝ) ^ ((1 : ℝ) / 3) ∧ (245 : ℝ) ^ ((1 : ℝ) / 3) < (247 : ℝ) ^ ((1 : ℝ) / 3)))

end GoodBox
