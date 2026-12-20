import Mathlib.Analysis.Normed.Group.AddCircle
import GoodBox.Spec

/-!
# Lean statements: Bracelet lifting and strict right-monotonicity on circle and fraction graphs
# (Section 3 of the paper; no proofs)

Paper: "Higher-arity good-box expansions, strict right-monotonicity on circle and fraction graphs, and
perturbed P_0-lattices for Shannon capacity" (2026), Section 3 (`main.tex` l.321–462): Definition 3.1,
Lemma 3.2 (`lem:bracelet-lift`), Lemma 3.4 (`lem:torus-emb`), Theorem 3.5 (`thm:finite-power`),
Corollaries 3.6–3.8 (`cor:strict-attained`, `cor:dichotomy`, `cor:closed-nonattain`), and
Proposition 3.9 (`prop:c5-line`).
-/

namespace GoodBox

/-! ### Bracelet graphs `B_{M, n}` and circle graphs `E_x^o`, `E_x^c` -/

/-- Vertex type of the bracelet graph `B_{M, n}` (`main.tex` Definition 3.1): `root` (`0`), even little beads
`(2t, 0)` (`t ∈ [n]`), and odd big beads `(2t - 1, l)` (`t ∈ [n]`, `l ∈ [M - 1]`). -/
inductive BraceletVert (M n : ℕ) : Type
  | root : BraceletVert M n
  | even : Fin n → BraceletVert M n
  | odd : Fin n → Fin (M - 1) → BraceletVert M n
  deriving DecidableEq

/-- Coordinate index `s ∈ {0, 1, …, 2n}` of a vertex of `B_{M, n}` (`root ↦ 0`, `even t ↦ 2(t+1)`,
`odd t l ↦ 2t + 1`). -/
def braceletPos {M n : ℕ} : BraceletVert M n → ℕ
  | .root => 0
  | .even t => 2 * t.1 + 2
  | .odd t _ => 2 * t.1 + 1

/-- The bracelet graph `B_{M, n}` (`main.tex` Definition 3.1). -/
def braceletGraph (M n : ℕ) : SimpleGraph (BraceletVert M n) where
  Adj u v :=
    u ≠ v ∧
    ((u = .root ∧ (braceletPos v = 1 ∨ braceletPos v = 2 * n)) ∨
     (v = .root ∧ (braceletPos u = 1 ∨ braceletPos u = 2 * n)) ∨
     (u ≠ .root ∧ v ≠ .root ∧
       (Int.natAbs ((braceletPos u : ℤ) - (braceletPos v : ℤ)) = 1 ∨
        (braceletPos u = braceletPos v ∧ braceletPos u % 2 = 1))))
  symm := ⟨fun _ _ ⟨hne, h⟩ => by
    refine ⟨hne.symm, ?_⟩
    rcases h with h1 | h2 | ⟨hu, hv, h3 | h4⟩
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · refine Or.inr (Or.inr ⟨hv, hu, Or.inl ?_⟩)
      rw [← Int.natAbs_neg, neg_sub]; exact h3
    · exact Or.inr (Or.inr ⟨hv, hu, Or.inr ⟨h4.1.symm, h4.1 ▸ h4.2⟩⟩)⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- The real circle `𝕋 = ℝ / ℤ` (`AddCircle (1 : ℝ)`), with circular distance `d_𝕋(u, v) = dist u v ∈ [0, 1/2]`. -/
abbrev Circle : Type := AddCircle (1 : ℝ)

/-- Open circle graph `E_x^o` on `𝕋`: distinct `u, v` are adjacent iff `d_𝕋(u, v) < 1/x`. -/
noncomputable def openCircleGraph (x : ℝ) : SimpleGraph Circle where
  Adj u v := u ≠ v ∧ dist u v < 1 / x
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by rwa [dist_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- Closed circle graph `E_x^c` on `𝕋`: distinct `u, v` are adjacent iff `d_𝕋(u, v) ≤ 1/x`. -/
noncomputable def closedCircleGraph (x : ℝ) : SimpleGraph Circle where
  Adj u v := u ≠ v ∧ dist u v ≤ 1 / x
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by rwa [dist_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- The fourth cycle power `C_p^4` on `ZMod p`: distinct `u, v` are adjacent iff `d_p(u, v) ≤ 4`. -/
def cyclePow4 (p : ℕ) : SimpleGraph (ZMod p) where
  Adj u v := u ≠ v ∧ circDist p u v ≤ 4
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by unfold circDist at h ⊢; rwa [min_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- Attainment of Shannon capacity `Θ(G)` at a finite power `m ≥ 1`. -/
def AttainedAt {V : Type*} (G : SimpleGraph V) (m : ℕ) : Prop :=
  1 ≤ m ∧ shannonCap G = ((indepNum (strongPow G m) : ℝ)) ^ ((1 : ℝ) / (m : ℝ))

/-! ### Section 3 statements -/

/-- **Lemma 3.2** (`lem:bracelet-lift`): every binary good box `B(n_0, …, n_{d-1})` lifts to a rooted
`d`-edge-coloring of `K_{M^d + 1}` into `B_{M, n_i}` for every `M ≥ 2`, giving
`α(B_{M, n_0}ᶜ ⊠ ⋯ ⊠ B_{M, n_{d-1}}ᶜ) ≥ M^d + 1`. -/
def stmt_lem_bracelet_lift : Prop :=
  ∀ (d M : ℕ) (ns : Fin d → ℕ), 2 ≤ M → (∀ i, 1 ≤ ns i) → IsGoodBox ns →
    (∃ (O : Fin (M ^ d + 1)) (col : Fin (M ^ d + 1) → Fin (M ^ d + 1) → Fin d)
       (φ : ∀ i : Fin d, Fin (M ^ d + 1) → BraceletVert M (ns i)),
      (∀ u v, col u v = col v u) ∧
      (∀ i u, φ i u = .root ↔ u = O) ∧
      (∀ i u v, u ≠ v → col u v = i → (braceletGraph M (ns i)).Adj (φ i u) (φ i v))) ∧
    M ^ d + 1 ≤ indepNum (strongProdFam (fun i : Fin d => (braceletGraph M (ns i))ᶜ))

/-- **Lemma 3.4** (`lem:torus-emb`): bracelet embedding by shifts on `𝕋^m` into open circle graphs, closed circle
graphs, and finite fraction graphs. -/
def stmt_lem_torus_emb : Prop :=
  (∀ (x x' : ℝ) (m M : ℕ), 2 ≤ x → x < x' → ∀ (_hm : 1 ≤ m) (_hM : 2 ≤ M),
    ∀ (v : Fin M → (Fin m → Circle)),
      Function.Injective v →
      (strongPow (openCircleGraph x) m).IsIndepSet (Set.range v) →
      let eps : ℝ := 1 / x - 1 / x'
      let Δ₀ : ℝ := (Finset.univ : Finset (Fin m)).sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun r => dist (v ⟨0, by omega⟩ r) (v ⟨1, by omega⟩ r))
      (∀ n : ℕ, 1 ≤ n → Δ₀ / eps ≤ (n : ℝ) →
        Nonempty ((braceletGraph M n) →g (strongPow (openCircleGraph x') m)ᶜ)) ∧
      (∀ n : ℕ, 1 ≤ n → Δ₀ / eps < (n : ℝ) →
        Nonempty ((braceletGraph M n) →g (strongPow (closedCircleGraph x') m)ᶜ))) ∧
  (∀ (a b p q m M : ℕ), 1 ≤ b → 1 ≤ q → 2 * b ≤ a → a * q < p * b → ∀ (_hm : 1 ≤ m) (_hM : 2 ≤ M),
    ∀ (v : Fin M → (Fin m → ZMod a)),
      Function.Injective v →
      (strongPow (fracGraph a b) m).IsIndepSet (Set.range v) →
      let eps : ℝ := (b : ℝ) / (a : ℝ) - (q : ℝ) / (p : ℝ)
      let Δ₀ : ℝ := ((Finset.univ : Finset (Fin m)).sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun r => circDist a (v ⟨0, by omega⟩ r) (v ⟨1, by omega⟩ r)) : ℝ) / (a : ℝ)
      ∀ n : ℕ, 1 ≤ n → Δ₀ / eps ≤ (n : ℝ) →
        Nonempty ((braceletGraph M n) →g (strongPow (fracGraph p q) m)ᶜ))

/-- **Theorem 3.5** (`thm:finite-power`): finite-power strict monotonicity on open circle, fraction, and closed
circle graphs via good boxes. -/
def stmt_thm_finite_power : Prop :=
  ∀ (x x' : ℝ) (m : ℕ), 2 ≤ x → x < x' → 1 ≤ m →
    let M := indepNum (strongPow (openCircleGraph x) m)
    let eps : ℝ := 1 / x - 1 / x'
    (2 ^ m ≤ M ∧ (M : ℝ) ≤ (Nat.ceil x : ℝ) ^ m) ∧
    (∀ D n : ℕ, 1 ≤ D → 1 ≤ n → 1 / (2 * eps) ≤ (n : ℝ) → IsGoodBox (fun _ : Fin D => n) →
      M ^ D + 1 ≤ indepNum (strongPow (openCircleGraph x') (m * D)) ∧
      ((M : ℝ) ^ ((1 : ℝ) / (m : ℝ)) < ((M ^ D + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / ((m * D : ℕ) : ℝ)) ∧
        ((M ^ D + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / ((m * D : ℕ) : ℝ)) ≤ shannonCap (openCircleGraph x')) ∧
      ∀ p q : ℕ, 1 ≤ p → 1 ≤ q → x' = (p : ℝ) / (q : ℝ) →
        M ^ D + 1 ≤ indepNum (strongPow (fracGraph p q) (m * D)) ∧
        ((M ^ D + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / ((m * D : ℕ) : ℝ)) ≤ shannonCap (fracGraph p q)) ∧
    (∀ D nc : ℕ, 1 ≤ D → 1 ≤ nc → 1 / (2 * eps) < (nc : ℝ) → IsGoodBox (fun _ : Fin D => nc) →
      M ^ D + 1 ≤ indepNum (strongPow (closedCircleGraph x') (m * D)) ∧
      ((M : ℝ) ^ ((1 : ℝ) / (m : ℝ)) < ((M ^ D + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / ((m * D : ℕ) : ℝ)) ∧
        ((M ^ D + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / ((m * D : ℕ) : ℝ)) ≤ shannonCap (closedCircleGraph x')))

/-- **Corollary 3.6** (`cor:strict-attained`): strict increase of `Θ(E_x^o)` from the right at every point
where `Θ` is attained at a finite power (including every integer `k ≥ 2` and `5/2`, with exact fraction-graph
strict inequality `Θ(E_{p/q}) > Θ(E_{a/b})`). -/
def stmt_cor_strict_attained : Prop :=
  (∀ x x' : ℝ, 2 ≤ x → x < x' → (∃ m, AttainedAt (openCircleGraph x) m) →
    shannonCap (openCircleGraph x) < shannonCap (openCircleGraph x')) ∧
  (∀ k p q : ℕ, 2 ≤ k → 1 ≤ p → 1 ≤ q → (k : ℝ) < (p : ℝ) / (q : ℝ) →
    (k : ℝ) < shannonCap (fracGraph p q)) ∧
  (∀ p q : ℕ, 1 ≤ p → 1 ≤ q → (5 : ℝ) / 2 < (p : ℝ) / (q : ℝ) →
    Real.sqrt 5 < shannonCap (fracGraph p q))

/-- **Corollary 3.7** (`cor:dichotomy`): any interval of constancy `[x, x + δ]` for `y ↦ Θ(E_y^o)` consists of
points `[x, x + δ)` where `Θ` is not attained at any finite power. -/
def stmt_cor_dichotomy : Prop :=
  ∀ x δ : ℝ, 2 ≤ x → 0 < δ →
    (∀ y, x ≤ y → y ≤ x + δ → shannonCap (openCircleGraph y) = shannonCap (openCircleGraph x)) →
    ∀ y, x ≤ y → y < x + δ → ∀ m, ¬ AttainedAt (openCircleGraph y) m

/-- **Corollary 3.8** (`cor:closed-nonattain`): for every `x > 2`, `Θ(E_x^c)` is never attained at any finite
power, and this threshold is sharp (`Θ(E_2^c) = 1 = α(E_2^c)`). -/
def stmt_cor_closed_nonattain : Prop :=
  (∀ (x : ℝ) (m : ℕ), 2 < x → 1 ≤ m →
    ∃ D : ℕ, 1 ≤ D ∧
      (indepNum (strongPow (closedCircleGraph x) m)) ^ D + 1 ≤
        indepNum (strongPow (closedCircleGraph x) (m * D)) ∧
      ((indepNum (strongPow (closedCircleGraph x) m) : ℝ)) ^ ((1 : ℝ) / (m : ℝ)) <
        shannonCap (closedCircleGraph x) ∧
      ¬ AttainedAt (closedCircleGraph x) m) ∧
  (indepNum (closedCircleGraph 2) = 1 ∧ shannonCap (closedCircleGraph 2) = 1)

/-- **Proposition 3.9** (`prop:c5-line`): sharpening by a factor of `5` near `C_5` via `s ↦ (sn, 2sn) mod (5n + 1)`. -/
def stmt_prop_c5_line : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    let p := 5 * n + 1
    let q := 2 * n
    (Nonempty ((cyclePow4 p) →g (strongPow (fracGraph p q) 2)ᶜ)) ∧
    (Nonempty ((braceletGraph 5 n) →g (strongPow (fracGraph p q) 2)ᶜ)) ∧
    ∀ D : ℕ, 1 ≤ D → IsGoodBox (fun _ : Fin D => n) →
      5 ^ D + 1 ≤ indepNum (strongPow (fracGraph p q) (2 * D)) ∧
      Real.sqrt 5 < ((5 ^ D + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / ((2 * D : ℕ) : ℝ)) ∧
      ((5 ^ D + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / ((2 * D : ℕ) : ℝ)) ≤ shannonCap (fracGraph p q)

end GoodBox
