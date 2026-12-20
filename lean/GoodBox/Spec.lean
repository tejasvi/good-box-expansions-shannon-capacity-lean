import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Lean statements: Higher-arity good-box expansions, k-ary good boxes, perturbed P0-lattices,
# and the Thue-Morse subgroup capacity threshold (Sections 2, 4, 5, 6; no proofs)

Paper: "Higher-arity good-box expansions, strict right-monotonicity on circle and fraction graphs, and
perturbed P_0-lattices for Shannon capacity" (2026), Sections 2, 4, 5, and 6 (`main.tex` l.47–319, 463–793).
Every theorem in this specification is self-contained with zero external preprint premises.
-/

namespace GoodBox

/-! ### Strong products, Shannon capacity, fraction graphs, and subgroup capacity -/

/-- The strong product `G_0 ⊠ ⋯ ⊠ G_{d-1}` of a finite family of simple graphs. -/
def strongProdFam {d : ℕ} {V : Fin d → Type*} (G : ∀ i : Fin d, SimpleGraph (V i)) :
    SimpleGraph (∀ i : Fin d, V i) where
  Adj u v := u ≠ v ∧ ∀ i : Fin d, u i = v i ∨ (G i).Adj (u i) (v i)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, fun i => (h i).imp Eq.symm (fun hab => (G i).symm.symm _ _ hab)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- The `d`-th strong product power `G^{\boxtimes d}`. -/
def strongPow {V : Type*} (G : SimpleGraph V) (d : ℕ) : SimpleGraph (Fin d → V) :=
  strongProdFam (fun _ : Fin d => G)

/-- Independence number `α(G)` as the supremum of cardinalities of finite independent sets. -/
noncomputable def indepNum {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup {n : ℕ | ∃ S : Finset V, S.card = n ∧ G.IsIndepSet (S : Set V)}

/-- Shannon capacity `Θ(G) = sup_{d ≥ 1} α(G^{\boxtimes d})^{1/d}`. -/
noncomputable def shannonCap {V : Type*} (G : SimpleGraph V) : ℝ :=
  sSup {r : ℝ | ∃ d : ℕ, 1 ≤ d ∧ r = ((indepNum (strongPow G d) : ℝ)) ^ ((1 : ℝ) / (d : ℝ))}

/-- Circular distance `d_p(u, v) = min((u - v) mod p, (v - u) mod p)` on `ZMod p`. -/
def circDist (p : ℕ) (u v : ZMod p) : ℕ :=
  min (u - v).val (v - u).val

/-- The fraction graph `E_{p/q}` on `ZMod p`: distinct `u, v` are adjacent iff `d_p(u, v) < q`. -/
def fracGraph (p q : ℕ) : SimpleGraph (ZMod p) where
  Adj u v := u ≠ v ∧ circDist p u v < q
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by unfold circDist at h ⊢; rwa [min_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- Complement of the odd cycle `C_{2n+1}` on `ZMod (2n + 1)`: distinct `u, v` adjacent iff `d_{2n+1}(u, v) ≠ 1`. -/
def oddCycleComp (n : ℕ) : SimpleGraph (ZMod (2 * n + 1)) where
  Adj u v := u ≠ v ∧ circDist (2 * n + 1) u v ≠ 1
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by unfold circDist at h ⊢; rwa [min_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- Subgroup independence number `α_grp(G)` for a graph on an additive abelian group `A`. -/
noncomputable def subgrpIndepNum {A : Type*} [AddCommGroup A] (G : SimpleGraph A) : ℕ :=
  sSup {n : ℕ | ∃ H : AddSubgroup A, ∃ S : Finset A,
    (S : Set A) = (H : Set A) ∧ S.card = n ∧ G.IsIndepSet (S : Set A)}

/-- Subgroup Shannon capacity `Θ_grp(G) = sup_{d ≥ 1} α_grp(G^{\boxtimes d})^{1/d}`. -/
noncomputable def subgrpShannonCap {A : Type*} [AddCommGroup A] (G : SimpleGraph A) : ℝ :=
  sSup {r : ℝ | ∃ d : ℕ, 1 ≤ d ∧ r = ((subgrpIndepNum (strongPow G d) : ℝ)) ^ ((1 : ℝ) / (d : ℝ))}

/-- Multicolor homomorphism Ramsey lower bound `R_hom^d(C_{2n-1}) ≥ N + 1`: there exists a symmetric
`d`-edge-coloring of `K_N` in which no color class receives a graph homomorphism from `C_{2n-1}`. -/
def HasOddCycleFreeColoring (d n N : ℕ) : Prop :=
  ∃ col : Fin N → Fin N → Fin d, (∀ u v, col u v = col v u) ∧
    ∀ i : Fin d, ¬ ∃ f : ZMod (2 * n - 1) → Fin N,
      ∀ u v : ZMod (2 * n - 1), circDist (2 * n - 1) u v = 1 → f u ≠ f v ∧ col (f u) (f v) = i

/-! ### Section 4 & Section 2: `k`-ary and binary good boxes and expansions -/

/-- The `k`-ary box `B_k(n_0, …, n_{d-1}) = [kn_0] × ⋯ × [kn_{d-1}]` (Definition 4.1). -/
def kBox (k : ℕ) {d : ℕ} (ns : Fin d → ℕ) : Set (Fin d → ℕ) :=
  {x | ∀ i, 1 ≤ x i ∧ x i ≤ k * ns i}

/-- One-dimensional `k`-ary boundary `∂_k[kn] = {1, kn} ∪ {x ∈ [kn] : 2 ≤ x mod k ≤ k - 1}`. -/
def kBdry1 (k n : ℕ) : Set ℕ :=
  {x | 1 ≤ x ∧ x ≤ k * n ∧ (x = 1 ∨ x = k * n ∨ (2 ≤ x % k ∧ x % k ≤ k - 1))}

/-- Box `k`-ary boundary `∂_k B_k(n_0, …, n_{d-1})`. -/
def kBdry (k : ℕ) {d : ℕ} (ns : Fin d → ℕ) : Set (Fin d → ℕ) :=
  {x ∈ kBox k ns | ∃ i, x i ∈ kBdry1 k (ns i)}

/-- One-dimensional `k`-ary separation relation `x ~_k y` on `ℕ`. -/
def kSim1 (k x y : ℕ) : Prop :=
  x = y ∨
    let a := max x y
    let b := min x y
    a - b = 1 ∨ (2 ≤ (a - b) % k ∧ (a - b) % k ≤ k - 1)

/-- Coordinatewise `k`-ary separation relation `x ~_k y` on `Fin d → ℕ`. -/
def kSim (k : ℕ) {d : ℕ} (x y : Fin d → ℕ) : Prop :=
  x = y ∨ ∃ i : Fin d, x i ≠ y i ∧ kSim1 k (x i) (y i)

/-- `B_k(n_0, …, n_{d-1})` is `k`-good if it admits a `k`-skeleton `S ⊆ ∂_k B_k` of size `k^d` (Definition 4.1). -/
def IsKGoodBox (k : ℕ) {d : ℕ} (ns : Fin d → ℕ) : Prop :=
  ∃ S : Finset (Fin d → ℕ), S.card = k ^ d ∧
    (∀ x ∈ S, x ∈ kBdry k ns) ∧ ∀ x ∈ S, ∀ y ∈ S, kSim k x y

/-- Binary good box `B(n_0, …, n_{d-1})` (Section 2, `k = 2` special case of `IsKGoodBox`). -/
abbrev IsGoodBox {d : ℕ} (ns : Fin d → ℕ) : Prop :=
  IsKGoodBox 2 ns

/-- Binary `1 → r` expansion `(m; a_0, …, a_{r-1})` (Definition 2.1). -/
def IsExpansion (m : ℕ) {r : ℕ} (as : Fin r → ℕ) : Prop :=
  ∃ ψ : {s : ℕ // 1 ≤ s ∧ s ≤ 2 * m} × Fin (2 ^ (r - 1)) → (Fin r → ℕ),
    Function.Injective ψ ∧
    (∀ p, ψ p ∈ kBox 2 as) ∧
    (∀ s i, s.1 ∈ kBdry1 2 m → ψ (s, i) ∈ kBdry 2 as) ∧
    ∀ s s' i j, kSim1 2 s.1 s'.1 → kSim 2 (ψ (s, i)) (ψ (s', j))

/-- `k`-ary `(m; a, b)`-expansion (Definition 4.4). -/
def IsKExpansion (k m a b : ℕ) : Prop :=
  ∃ ψ : {s : ℕ // 1 ≤ s ∧ s ≤ k * m} × Fin k → ℕ × ℕ,
    (∀ p, 1 ≤ (ψ p).1 ∧ (ψ p).1 ≤ k * a ∧ 1 ≤ (ψ p).2 ∧ (ψ p).2 ≤ k * b) ∧
    (∃ φ : ZMod k × Fin k → ZMod k × ZMod k, Function.Bijective φ ∧
      ∀ s j, (((ψ (s, j)).1 : ZMod k), ((ψ (s, j)).2 : ZMod k)) = φ ((s.1 : ZMod k), j)) ∧
    (∀ s j, s.1 ∈ kBdry1 k m → (ψ (s, j)).1 ∈ kBdry1 k a ∨ (ψ (s, j)).2 ∈ kBdry1 k b) ∧
    ∀ s₁ j₁ s₂ j₂, (s₁, j₁) ≠ (s₂, j₂) → kSim1 k s₁.1 s₂.1 →
      ((ψ (s₁, j₁)).1 ≠ (ψ (s₂, j₂)).1 ∧ kSim1 k (ψ (s₁, j₁)).1 (ψ (s₂, j₂)).1) ∨
      ((ψ (s₁, j₁)).2 ≠ (ψ (s₂, j₂)).2 ∧ kSim1 k (ψ (s₁, j₁)).2 (ψ (s₂, j₂)).2)

/-! ### Section 2 & Section 4 recurrences -/

/-- The top side `c(m, t) = ⌊(2tm - 1)/(t - 1)⌋` of Proposition 2.3. -/
def cTop (m t : ℕ) : ℕ :=
  (2 * t * m - 1) / (t - 1)

/-- Zhu's binary-partition recurrence `f_n(a)` (`f_n(a) = 1` for `a ≥ n`, `f_n(a) = f_n(a+1) + f_n(2a)`). -/
def zhuF (n a : ℕ) : ℕ :=
  if 1 ≤ a ∧ a < n then zhuF n (a + 1) + zhuF n (2 * a) else 1
termination_by n - a
decreasing_by all_goals omega

/-- Zhu's dimension `r_n = f_n(1) = b(2n - 2)`. -/
def zhuR (n : ℕ) : ℕ := zhuF n 1

/-- Restricted `t = 2` dynamic-programming recurrence `g_n^{(2)}(a)`. -/
def gRec2 (n a : ℕ) : ℕ :=
  if 1 ≤ a ∧ a < n then
    min (gRec2 n (a + 1) + gRec2 n (2 * a))
      (gRec2 n (a + 2) + gRec2 n (2 * a + 1) + gRec2 n (2 * a + 3) + gRec2 n (4 * a - 1))
  else 1
termination_by n - a
decreasing_by all_goals omega

private theorem cTop_ge_two_mul {a t : ℕ} (ha : 1 ≤ a) (ht : 2 ≤ t) : 2 * a ≤ cTop a t := by
  unfold cTop
  rw [Nat.le_div_iff_mul_le (by omega)]
  have h1 : 2 * a * (t - 1) + 2 * a = 2 * a * t := by
    rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
  have h2 : 2 * a * t = 2 * t * a := by ring
  omega

/-- Full higher-arity dynamic-programming recurrence `g_n(a)` (`main.tex` l.210–214). -/
def gRec (n a : ℕ) : ℕ :=
  if h : 1 ≤ a ∧ a < n then
    let T := max 2 (n - a)
    let bestT := (Finset.Icc 2 T).attach.inf'
      ⟨⟨2, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩⟩, Finset.mem_attach _ _⟩ fun ⟨t, ht⟩ =>
        have ht2 : 2 ≤ t := (Finset.mem_Icc.mp ht).1
        have _hc : 2 * a ≤ cTop a t := cTop_ge_two_mul h.1 ht2
        gRec n (a + t) + (∑ j ∈ Finset.range t, gRec n (2 * a + 2 * j + 1)) + gRec n (cTop a t)
    min (gRec n (a + 1) + gRec n (2 * a)) bestT
  else 1
termination_by n - a
decreasing_by all_goals omega

/-- Reduced good-box dimension `d_n = g_n(1)`. -/
def redD (n : ℕ) : ℕ := gRec n 1

/-- Capacity excess `e(k) = (2^k + 1)^{1/k} - 2` over `2`. -/
noncomputable def capExcess (k : ℕ) : ℝ :=
  (((2 : ℝ) ^ k + 1) ^ ((1 : ℝ) / (k : ℝ))) - 2

/-- `k`-ary good-box recurrence `F_k(m)` (`F_k(0) = 1`, `F_k(m) = F_k(m - 1) + F_k(⌈(m - 1)/k⌉)`). -/
def karyF (k m : ℕ) : ℕ :=
  if _h : 1 ≤ m ∧ 2 ≤ k then karyF k (m - 1) + karyF k ((m - 1 + k - 1) / k) else 1
termination_by m
decreasing_by
  · omega
  · rw [Nat.div_lt_iff_lt_mul (by omega)]
    have h1 : (m - 1) * 2 ≤ (m - 1) * k := Nat.mul_le_mul_left (m - 1) _h.2
    have h2 : m * k = (m - 1) * k + k := by
      conv_lhs => rw [← Nat.sub_add_cancel _h.1]
      rw [Nat.add_mul, one_mul]
    omega

/-! ### Section 2 statements -/

/-- **Lemma 2.2** (`lem:comp`): composition of a good box with a `1 → k` expansion. -/
def stmt_lem_comp : Prop :=
  ∀ (r k : ℕ) (ns : Fin (r + 1) → ℕ) (as : Fin k → ℕ), 1 ≤ k →
    (∀ i, 1 ≤ ns i) → (∀ j, 1 ≤ as j) →
    IsGoodBox ns → IsExpansion (ns (Fin.last r)) as →
    IsGoodBox (Fin.append (fun i : Fin r => ns i.castSucc) as)

/-- **Proposition 2.3** (`prop:psi-mt`): explicit `1 → (t + 2)` expansion for all `t ≥ 2, m ≥ 1`. -/
def stmt_prop_psi_mt : Prop :=
  ∀ m t : ℕ, 1 ≤ m → 2 ≤ t →
    let as : Fin (t + 2) → ℕ := fun idx =>
      if idx.1 = 0 then m + t
      else if idx.1 ≤ t then 2 * m + 2 * (idx.1 - 1) + 1
      else cTop m t
    IsExpansion m as

/-- **Theorem 2.4** (`thm:zhu-main`, parts (1)–(3) plus the general Abel summation certificate of part (4)). -/
def stmt_thm_zhu_main : Prop :=
  (∀ n : ℕ, 1 ≤ n →
    IsGoodBox (fun _ : Fin (redD n) => n) ∧
    2 ^ redD n + 1 ≤ indepNum (strongPow (oddCycleComp n) (redD n)) ∧
    (((2 : ℝ) ^ redD n + 1) ^ ((1 : ℝ) / (redD n : ℝ))) ≤ shannonCap (oddCycleComp n) ∧
    (2 ≤ n → HasOddCycleFreeColoring (redD n) n (2 ^ redD n + 1))) ∧
  (redD 7 ≤ 18 ∧ zhuR 7 = 20 ∧ ∀ n : ℕ, (n = 7 ∨ 9 ≤ n) → redD n ≤ gRec2 n 1 ∧ gRec2 n 1 < zhuR n) ∧
  (∀ n : ℕ, 26 ≤ n →
    redD n ≤ gRec2 n 1 ∧
    ((gRec2 n 1 : ℝ)) ≤ (1 - (692 : ℝ) / 117507) * (zhuR n : ℝ)) ∧
  (∀ (M Kmax : ℕ) (A B : ℕ → ℕ) (lam : ℝ), 2 ≤ M → M ≤ Kmax → 0 < lam →
    (∀ n, M ≤ n → zhuR n = ∑ l ∈ Finset.Icc M Kmax, A l * zhuF n l) →
    (∀ n, M ≤ n → gRec2 n 1 ≤ ∑ l ∈ Finset.Icc M Kmax, B l * zhuF n l) →
    (∀ K ∈ Finset.Icc M Kmax,
      ((∑ l ∈ Finset.Icc M K, B l : ℕ) : ℝ) ≤ lam * ((∑ l ∈ Finset.Icc M K, A l : ℕ) : ℝ)) →
    ∀ n, M ≤ n → (redD n : ℝ) ≤ lam * (zhuR n : ℝ))

/-- **Corollary 2.5** (`cor:zhu-excess`): doubly-exponential gain in the capacity excess `e(d) / e(r) > 2^{r - d}`. -/
def stmt_cor_zhu_excess : Prop :=
  (∀ d r : ℕ, 2 ≤ d → d < r → (2 : ℝ) ^ (r - d) < capExcess d / capExcess r) ∧
  (∀ n : ℕ, (n = 7 ∨ 9 ≤ n) →
    (2 : ℝ) ^ (zhuR n - redD n) < (shannonCap (oddCycleComp n) - 2) / capExcess (zhuR n)) ∧
  (∀ n : ℕ, 26 ≤ n →
    (2 : ℝ) ^ ((zhuR n : ℝ) / 170) < (shannonCap (oddCycleComp n) - 2) / capExcess (zhuR n))

/-! ### Section 4 statements -/

/-- **Lemma 4.2** (`lem:kary-link`): `k`-good box yields an independent set of size `k^d + 1` in the strong product
of fraction graphs `E_{(kn_i + 1)/n_i}`. -/
def stmt_lem_kary_link : Prop :=
  ∀ (k d : ℕ) (ns : Fin d → ℕ), 2 ≤ k → (∀ i, 1 ≤ ns i) → IsKGoodBox k ns →
    k ^ d + 1 ≤ indepNum (strongProdFam (fun i : Fin d => fracGraph (k * ns i + 1) (ns i)))

/-- **Lemma 4.3** (`lem:kary-down`): downward closure of `k`-good boxes. -/
def stmt_lem_kary_down : Prop :=
  ∀ (k d : ℕ) (ns ms : Fin d → ℕ), 2 ≤ k → (∀ i, 1 ≤ ms i ∧ ms i ≤ ns i) →
    IsKGoodBox k ns → IsKGoodBox k ms

/-- **Proposition 4.5** (`prop:kary-exp`): explicit `k`-ary `(m; m + k - 1, km)`-expansion
`ψ(s, j) = (s + kj, ks - j)`. -/
def stmt_prop_kary_exp : Prop :=
  ∀ k m : ℕ, 2 ≤ k → 1 ≤ m → IsKExpansion k m (m + k - 1) (k * m)

/-- **Theorem 4.6** (`thm:kary-main`): `k`-ary good-box dimension `d_n^{(k)} = F_k(⌈(n-1)/(k-1)⌉)` and explicit
two-sided bounds on `log F_k(m)`. -/
def stmt_thm_kary_main : Prop :=
  (∀ k n : ℕ, 2 ≤ k → 1 ≤ n →
    let m := (n - 1 + (k - 1) - 1) / (k - 1)
    let d := karyF k m
    IsKGoodBox k (fun _ : Fin d => n) ∧
    k ^ d + 1 ≤ indepNum (strongPow (fracGraph (k * n + 1) n) d) ∧
    ((k : ℝ) < (((k : ℝ) ^ d + 1) ^ ((1 : ℝ) / (d : ℝ))) ∧
      (((k : ℝ) ^ d + 1) ^ ((1 : ℝ) / (d : ℝ))) ≤ shannonCap (fracGraph (k * n + 1) n))) ∧
  (∀ k m : ℕ, 2 ≤ k → 2 ≤ m →
    Real.log (karyF k m : ℝ) ≤
      (Real.log (m : ℝ)) ^ 2 / (2 * Real.log (k : ℝ)) +
      (1 / 2 + Real.log 3 / Real.log (k : ℝ)) * Real.log (m : ℝ) +
      Real.log 6 + Real.log (k : ℝ) / 8) ∧
  (∀ k m : ℕ, 2 ≤ k → k ^ 2 ≤ m → 8 * (k : ℝ) * (Real.log (m : ℝ) / Real.log (k : ℝ)) ≤ (m : ℝ) →
    (Real.log (m : ℝ)) ^ 2 / (2 * Real.log (k : ℝ)) -
      Real.log (m : ℝ) * Real.log (8 * (Real.log (m : ℝ) / Real.log (k : ℝ))) / Real.log (k : ℝ) -
      Real.log (k : ℝ) ≤ Real.log (karyF k m : ℝ))

/-! ### Section 5: `P_0`-matrices and Buys–Polak–Zuiddam perturbation conjectures -/

/-- A real `d × d` matrix `M` is a `P_0`-matrix if every principal minor `det(M_S)` is nonnegative. -/
def IsP0Matrix {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ S : Finset (Fin d), 0 ≤ (M.submatrix (Subtype.val : S → Fin d) Subtype.val).det

/-- The `L_∞` minimum distance of the integer lattice `L(A) = A ℤ^d` is at least `q`. -/
def LatticeMinDistGe {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (q : ℕ) : Prop :=
  ∀ y : Fin d → ℤ, y ≠ 0 → (q : ℝ) ≤ ‖(A.map (Int.cast : ℤ → ℝ)).mulVec (fun i => (y i : ℝ))‖

/-- The `L_∞` minimum distance of `L(A)` equals `q`. -/
def LatticeMinDistEq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (q : ℕ) : Prop :=
  LatticeMinDistGe A q ∧
    ∃ y : Fin d → ℤ, y ≠ 0 ∧ ‖(A.map (Int.cast : ℤ → ℝ)).mulVec (fun i => (y i : ℝ))‖ = (q : ℝ)

/-- **Lemma 5.1** (`lem:p0-crit`): `P_0`-matrix lattice criterion for subgroup independence number. -/
def stmt_lem_p0_crit : Prop :=
  ∀ (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℤ) (p q : ℕ), 1 ≤ d → 1 ≤ p → 1 ≤ q → 2 * q ≤ p →
    A * B = (p : ℤ) • (1 : Matrix (Fin d) (Fin d) ℤ) → B.det = (p : ℤ) →
    IsP0Matrix (A.map (Int.cast : ℤ → ℝ) - (q : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) →
    LatticeMinDistGe A q ∧ p ≤ subgrpIndepNum (strongPow (fracGraph p q) d)

/-- Parameters `(a, D, p', q', p'/a)` of the 5-parameter BPZ perturbation (`main.tex` l.621–627). -/
def bpzA (d b k t r : ℕ) : ℤ := (k : ℤ) * (b : ℤ) ^ d + (t : ℤ) * (b : ℤ) ^ (d - 1) + (r : ℤ)
def bpzD (d b k t : ℕ) : ℤ := (k : ℤ) * (b : ℤ) ^ (d - 1) + (t : ℤ) * (b : ℤ) ^ (d - 2)
def bpzP (d b k t r : ℕ) : ℤ := (bpzA d b k t r) ^ (d - 2) * ((k : ℤ) * bpzA d b k t r + (t : ℤ) * bpzD d b k t)
def bpzQ (d b k t r : ℕ) : ℤ :=
  (bpzA d b k t r) ^ (d - 3) * ((k : ℤ) * (b : ℤ) * bpzA d b k t r + (t : ℤ) * (bpzA d b k t r - (r : ℤ)))
def bpzPdivA (d b k t r : ℕ) : ℤ :=
  (bpzA d b k t r) ^ (d - 3) * ((k : ℤ) * bpzA d b k t r + (t : ℤ) * bpzD d b k t)

/-- Perturbed integer matrix `B' = B_{d,k,b,r,s} + s C̃_b (I_d - C_b)⁻¹` (`main.tex` l.629–637). -/
def bpzBMat (d b k t r : ℕ) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun i j =>
    if i = j then bpzD d b k t
    else if i.1 < j.1 then -((r : ℤ) * (b : ℤ) ^ (j.1 - i.1 - 1))
    else
      (k : ℤ) * (b : ℤ) ^ (d - (i.1 - j.1 + 1)) +
        if i.1 < d - 1 then (t : ℤ) * (b : ℤ) ^ (d - 2 - (i.1 - j.1)) else 0

/-- Sparse integer matrix `X' = A' - q' I_d` (`main.tex` l.639–641). -/
def bpzXMat (d b k t r : ℕ) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun i j =>
    if 0 < i.1 ∧ i.1 < d - 1 ∧ j.1 + 1 = i.1 then -(bpzPdivA d b k t r)
    else if i.1 = d - 1 ∧ j.1 = d - 2 then -((k : ℤ) * (bpzA d b k t r) ^ (d - 2))
    else if i.1 = d - 1 ∧ j.1 = d - 1 then (r : ℤ) * (t : ℤ) * (bpzA d b k t r) ^ (d - 3)
    else if i.1 = 0 ∧ j.1 = d - 2 then (r : ℤ) * (t : ℤ) * (b : ℤ) ^ (d - 2) * (bpzA d b k t r) ^ (d - 3)
    else if i.1 = 0 ∧ j.1 = d - 1 then (r : ℤ) * (bpzA d b k t r) ^ (d - 2)
    else 0

/-- Integer matrix `A' = q' I_d + X'`. -/
def bpzAMat (d b k t r : ℕ) : Matrix (Fin d) (Fin d) ℤ :=
  bpzQ d b k t r • (1 : Matrix (Fin d) (Fin d) ℤ) + bpzXMat d b k t r

/-- **Theorem 5.2** (`thm:bpz-pert`): exact determinant, inverse, all `2^d` principal minors of `X'`, and
subgroup capacity bound for the 5-parameter perturbation family. -/
def stmt_thm_bpz_pert : Prop :=
  ∀ (d b k t r : ℕ) (hd : 3 ≤ d), 1 ≤ b → 1 ≤ k + t →
    let a := bpzA d b k t r
    let p' := bpzP d b k t r
    let q' := bpzQ d b k t r
    let pdiv := bpzPdivA d b k t r
    let B' := bpzBMat d b k t r
    let X' := bpzXMat d b k t r
    let A' := bpzAMat d b k t r
    (B'.det = p' ∧ A' * B' = p' • (1 : Matrix (Fin d) (Fin d) ℤ)) ∧
    ((∀ S : Finset (Fin d),
      (X'.submatrix (Subtype.val : S → Fin d) Subtype.val).det =
        if S = ∅ then 1
        else if S = {⟨d - 1, by omega⟩} then (r : ℤ) * (t : ℤ) * a ^ (d - 3)
        else if S = Finset.univ.erase ⟨d - 1, by omega⟩ then
          (r : ℤ) * (t : ℤ) * (b : ℤ) ^ (d - 2) * pdiv ^ (d - 2) * a ^ (d - 3)
        else if S = Finset.univ then
          (r : ℤ) * pdiv ^ (d - 2) *
            ((r : ℤ) * (t : ℤ) ^ 2 * (b : ℤ) ^ (d - 2) * a ^ (2 * d - 6) + (k : ℤ) * a ^ (2 * d - 4))
        else 0) ∧
      IsP0Matrix (X'.map (Int.cast : ℤ → ℝ))) ∧
    (2 * (b : ℤ) ≤ a →
      LatticeMinDistEq A' q'.toNat ∧
      p'.toNat ≤ subgrpIndepNum (strongPow (fracGraph p'.toNat q'.toNat) d) ∧
      ((p' : ℝ) = ((a : ℝ) / (b : ℝ)) ^ d *
        (1 - (r : ℝ) / (a : ℝ) - (r : ℝ) * (t : ℝ) * (b : ℝ) ^ (d - 1) / (a : ℝ) ^ 2)))

/-- **Corollary 5.3** (`cor:bpz-conj`): resolution of both Buys–Polak–Zuiddam perturbation conjectures for all
`d ≥ 3` and `l ≥ 1` (`(k, b, r, t) = (l, 2, 1, 1)`). -/
def stmt_cor_bpz_conj : Prop :=
  ∀ d l : ℕ, 3 ≤ d → 1 ≤ l →
    let p' := bpzP d 2 l 1 1
    let q' := bpzQ d 2 l 1 1
    let B' := bpzBMat d 2 l 1 1
    let A' := bpzAMat d 2 l 1 1
    A' * B' = p' • (1 : Matrix (Fin d) (Fin d) ℤ) ∧
    B'.det = p' ∧
    LatticeMinDistEq A' q'.toNat ∧
    IsP0Matrix (A'.map (Int.cast : ℤ → ℝ) - (q' : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) ∧
    p'.toNat ≤ subgrpIndepNum (strongPow (fracGraph p'.toNat q'.toNat) d)

/-! ### Section 6: Thue–Morse subgroup capacity threshold below `5/2` -/

/-- The `n`-th Prouhet–Thue–Morse bit `t_n = s_2(n) mod 2`. -/
def tmBit (n : ℕ) : Bool :=
  (Nat.digits 2 n).sum % 2 = 1

/-- The Prouhet–Thue–Morse constant `τ_TM = ∑_{n=0}^∞ t_n 2^{-(n+1)}`. -/
noncomputable def tmConst : ℝ :=
  ∑' n : ℕ, if tmBit n then ((2 : ℝ)⁻¹) ^ (n + 1) else 0

/-- The `k`-th Thue–Morse integer `T_k = ∑_{n < 2^k} t_n 2^{2^k - 1 - n}`. -/
def tmVal (k : ℕ) : ℕ :=
  ∑ n ∈ Finset.range (2 ^ k), if tmBit n then 2 ^ (2 ^ k - 1 - n) else 0

/-- Left shift `(σ^j W)_i = W_{i + j}` on bi-infinite binary words `ℤ → Bool`. -/
def wordShift (W : ℤ → Bool) (j : ℤ) : ℤ → Bool :=
  fun i => W (i + j)

/-- Bitwise complement of a bi-infinite binary word. -/
def wordComp (W : ℤ → Bool) : ℤ → Bool :=
  fun i => !(W i)

/-- The periodic anti-symmetric Thue–Morse word `U_k = (u_k ū_k)^∞` (`main.tex` l.720). -/
def tmWord (k : ℕ) : ℤ → Bool :=
  fun i =>
    let m := (i % (2 * (2 ^ k : ℤ))).toNat
    if m < 2 ^ k then tmBit m else !(tmBit (m - 2 ^ k))

/-- Lexicographic order `≤_lex` on right-infinite rays `i ↦ W i` (`i : ℕ`). -/
def rayLexLe (W₁ W₂ : ℤ → Bool) : Prop :=
  (∀ n : ℕ, W₁ n = W₂ n) ∨
    ∃ n : ℕ, (∀ m : ℕ, m < n → W₁ m = W₂ m) ∧ W₁ n = false ∧ W₂ n = true

/-- **Lemma 6.1** (`lem:tm-lex`): lexicographic extremality of `U_k` among anti-periodic bi-infinite words. -/
def stmt_lem_tm_lex : Prop :=
  ∀ k : ℕ,
    (∀ j : ℤ, wordShift (tmWord k) j 0 = false → rayLexLe (wordShift (tmWord k) j) (tmWord k)) ∧
    ∀ W : ℤ → Bool, wordShift W (2 ^ k : ℤ) = wordComp W →
      ∃ j : ℕ, j < 2 * 2 ^ k ∧ wordShift W (j : ℤ) 0 = false ∧ rayLexLe (tmWord k) (wordShift W (j : ℤ))

/-- The cyclic doubling-orbit subgroup `G_{2^k} = ⟨(1, 2, …, 2^{2^k - 1})⟩ ≤ (ℤ/(2^{2^k}+1)ℤ)^{2^k}`. -/
def tmSubgrp (k : ℕ) : AddSubgroup (Fin (2 ^ k) → ZMod (2 ^ (2 ^ k) + 1)) :=
  AddSubgroup.zmultiples (fun j : Fin (2 ^ k) => ((2 ^ j.1 : ℕ) : ZMod (2 ^ (2 ^ k) + 1)))

/-- **Theorem 6.2** (`thm:tm-group`): order and exact `L_∞` minimum distance `T_k + 1` of `G_{2^k}`, and strict
monotonicity of `λ_k = (T_k + 1)/(2^{2^k} + 1) → τ_TM`. -/
def stmt_thm_tm_group : Prop :=
  (∀ k : ℕ, 1 ≤ k →
    let dk := 2 ^ k
    let Nk := 2 ^ dk + 1
    Nat.card (tmSubgrp k) = Nk ∧
    (∀ g ∈ tmSubgrp k, g ≠ 0 → ∃ j : Fin dk, tmVal k + 1 ≤ circDist Nk (g j) 0) ∧
    (∃ g ∈ tmSubgrp k, g ≠ 0 ∧ ∀ j : Fin dk, circDist Nk (g j) 0 ≤ tmVal k + 1) ∧
    Nk ≤ subgrpIndepNum (strongPow (fracGraph Nk (tmVal k + 1)) dk) ∧
    ((2 : ℝ) < ((Nk : ℝ) ^ ((1 : ℝ) / (dk : ℝ))) ∧
      ((Nk : ℝ) ^ ((1 : ℝ) / (dk : ℝ))) ≤ subgrpShannonCap (fracGraph Nk (tmVal k + 1)))) ∧
  let lam : ℕ → ℝ := fun k => ((tmVal k + 1 : ℕ) : ℝ) / ((2 ^ (2 ^ k) + 1 : ℕ) : ℝ)
  (∀ k : ℕ,
    lam (k + 1) - lam k =
      ((2 ^ (2 ^ k) : ℝ) - 2 * (tmVal k : ℝ) - 1) /
        (((2 ^ (2 ^ (k + 1)) + 1 : ℕ) : ℝ) * ((2 ^ (2 ^ k) + 1 : ℕ) : ℝ)) ∧
    0 < lam (k + 1) - lam k) ∧
  Filter.Tendsto lam Filter.atTop (nhds tmConst)

/-- **Corollary 6.3** (`cor:tm-thresh`): for every rational `p/q > 1/τ_TM`, there exist `a/b = p/q` and `k ≥ 1`
with `α_grp(E_{a/b}^{\boxtimes 2^k}) ≥ 2^{2^k} + 1` and `Θ_grp(E_{a/b}) > 2`. -/
def stmt_cor_tm_thresh : Prop :=
  ∀ p q : ℕ, 1 ≤ p → 1 ≤ q → (1 : ℝ) / tmConst < (p : ℝ) / (q : ℝ) →
    ∃ k : ℕ, 1 ≤ k ∧
      let Nk := 2 ^ (2 ^ k) + 1
      let a := p * Nk
      let b := q * Nk
      Nk ≤ subgrpIndepNum (strongPow (fracGraph a b) (2 ^ k)) ∧
      (2 : ℝ) < ((Nk : ℝ) ^ ((1 : ℝ) / ((2 ^ k : ℕ) : ℝ))) ∧
      ((Nk : ℝ) ^ ((1 : ℝ) / ((2 ^ k : ℕ) : ℝ))) ≤ subgrpShannonCap (fracGraph a b)

end GoodBox
