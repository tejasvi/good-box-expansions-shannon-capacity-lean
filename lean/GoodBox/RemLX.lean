import GoodBox.Spec3
import GoodBox.TorusEmbAux

/-!
# Remark 3.3: Luo–Xu diameter Ramsey lower bound (`GoodBox.rem_lx`)

This file proves `GoodBox.rem_lx : GoodBox.stmt_rem_lx` (`main.tex` l.363–365): for every binary
good box `B(n^d)` (`n ≥ 1`, `d ≥ 1`) and every `r ≥ 2`, there is a symmetric `d`-edge-coloring of
`K_{r^d + 1}` such that every monochromatic subgraph `H` that is not `r`-colorable admits two
vertices `u, v` with no `H`-walk of length `< n` (hence `L_r(d) ≥ n`).

The proof lifts `B(n^d)` via `GoodBox.lem_bracelet_lift` into `braceletGraph r n`, verifies that
omitting any coordinate layer `s₀ ∈ {0, …, 2n}` of `B_{r, n}` leaves an `r`-colorable graph, and
projects `H`-walks onto `ZMod (2n + 1)` via `braceletPos` where every edge moves by circular
distance at most `1`.
-/

namespace GoodBox
namespace RemLXProof

open BraceletProof

/-- Proper `r`-coloring of the subgraph of `B_{r, n}` obtained by deleting all vertices at
coordinate `s₀ ∈ {0, …, 2n}`. -/
def beadColor {r n : ℕ} (hr : 2 ≤ r) (s₀ : ℕ) (w : BraceletVert r n) : Fin r :=
  if braceletPos w < s₀ then
    match w with
    | .root => ⟨0, by omega⟩
    | .even _ => ⟨0, by omega⟩
    | .odd _ l => ⟨l.1 + 1, by omega⟩
  else
    match w with
    | .root => ⟨0, by omega⟩
    | .even _ => ⟨1, by omega⟩
    | .odd _ l => if l.1 = 0 then ⟨0, by omega⟩ else ⟨l.1 + 1, by omega⟩

lemma beadColor_ne_of_adj {r n : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n) {s₀ : ℕ} (hs₀ : s₀ < 2 * n + 1)
    {u w : BraceletVert r n} (hu : braceletPos u ≠ s₀) (hw : braceletPos w ≠ s₀)
    (hadj : (braceletGraph r n).Adj u w) :
    beadColor hr s₀ u ≠ beadColor hr s₀ w := by
  have hodd_ne_one : ∀ (l : Fin (r - 1)),
      (if l.1 = 0 then (⟨0, by omega⟩ : Fin r) else ⟨l.1 + 1, by omega⟩) ≠ ⟨1, by omega⟩ := by
    intro l h
    have hv := congrArg Fin.val h
    by_cases hl : l.1 = 0
    · simp only [hl, ↓reduceIte] at hv; omega
    · simp only [hl, ↓reduceIte] at hv; omega
  have hodd_inj : ∀ (l₁ l₂ : Fin (r - 1)), l₁ ≠ l₂ →
      (if l₁.1 = 0 then (⟨0, by omega⟩ : Fin r) else ⟨l₁.1 + 1, by omega⟩) ≠
      (if l₂.1 = 0 then (⟨0, by omega⟩ : Fin r) else ⟨l₂.1 + 1, by omega⟩) := by
    intro l₁ l₂ hne h
    have hv := congrArg Fin.val h
    by_cases h1 : l₁.1 = 0 <;> by_cases h2 : l₂.1 = 0 <;> simp only [h1, h2, ↓reduceIte] at hv
    · exact hne (Fin.ext (by omega))
    · omega
    · omega
    · exact hne (Fin.ext (by omega))
  have hcase_root_odd : ∀ (l : Fin (r - 1)),
      braceletPos (BraceletVert.root : BraceletVert r n) ≠ s₀ →
      braceletPos (BraceletVert.odd ⟨0, hn⟩ l : BraceletVert r n) ≠ s₀ →
      beadColor hr s₀ (BraceletVert.root : BraceletVert r n) ≠
        beadColor hr s₀ (BraceletVert.odd ⟨0, hn⟩ l : BraceletVert r n) := by
    intro l h0 h1
    simp only [braceletPos] at h0 h1
    have hlt0 : 0 < s₀ := by omega
    have hlt1 : 1 < s₀ := by omega
    simp only [beadColor, braceletPos, hlt0, hlt1, ↓reduceIte]
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hcase_root_even :
      braceletPos (BraceletVert.root : BraceletVert r n) ≠ s₀ →
      braceletPos (BraceletVert.even ⟨n - 1, by omega⟩ : BraceletVert r n) ≠ s₀ →
      beadColor hr s₀ (BraceletVert.root : BraceletVert r n) ≠
        beadColor hr s₀ (BraceletVert.even ⟨n - 1, by omega⟩ : BraceletVert r n) := by
    intro h0 h2n
    simp only [braceletPos] at h0 h2n
    have hlt0 : 0 < s₀ := by omega
    have hge2n : ¬ (2 * (n - 1) + 2 < s₀) := by omega
    simp only [beadColor, braceletPos, hlt0, hge2n, ↓reduceIte]
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hcase_even_odd : ∀ (t₁ t₂ : Fin n) (l : Fin (r - 1)),
      Int.natAbs ((braceletPos (BraceletVert.even t₁ : BraceletVert r n) : ℤ) -
        (braceletPos (BraceletVert.odd t₂ l : BraceletVert r n) : ℤ)) = 1 →
      braceletPos (BraceletVert.even t₁ : BraceletVert r n) ≠ s₀ →
      braceletPos (BraceletVert.odd t₂ l : BraceletVert r n) ≠ s₀ →
      beadColor hr s₀ (.even t₁) ≠ beadColor hr s₀ (.odd t₂ l) := by
    intro t₁ t₂ l hdiff he ho
    by_cases hlt : braceletPos (BraceletVert.even t₁ : BraceletVert r n) < s₀
    · have hlt' : braceletPos (BraceletVert.odd t₂ l : BraceletVert r n) < s₀ := by omega
      simp only [beadColor, hlt, hlt', ↓reduceIte]
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    · have hlt' : ¬ (braceletPos (BraceletVert.odd t₂ l : BraceletVert r n) < s₀) := by omega
      simp only [beadColor, hlt, hlt', ↓reduceIte]
      exact (hodd_ne_one l).symm
  rcases bracelet_adj_dichotomy hn hadj with
    ⟨l, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
    (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
    ⟨t, l₁, l₂, hl, rfl, rfl⟩ |
    ⟨t₁, t₂, l, ht, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
    ⟨t, l, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact hcase_root_odd l hu hw
  · exact (hcase_root_odd l hw hu).symm
  · exact hcase_root_even hu hw
  · exact (hcase_root_even hw hu).symm
  · dsimp only [beadColor]
    have hsame : braceletPos (BraceletVert.odd t l₁ : BraceletVert r n) =
        braceletPos (BraceletVert.odd t l₂ : BraceletVert r n) := rfl
    rw [hsame]
    by_cases hlt : braceletPos (BraceletVert.odd t l₂ : BraceletVert r n) < s₀
    · simp only [hlt, ↓reduceIte]
      intro h; have hv := congrArg Fin.val h; dsimp at hv; exact hl (Fin.ext (by omega))
    · simp only [hlt, ↓reduceIte]
      exact hodd_inj l₁ l₂ hl
  · exact hcase_even_odd t₁ t₂ l (by simp only [braceletPos]; omega) hu hw
  · exact (hcase_even_odd t₁ t₂ l (by simp only [braceletPos]; omega) hw hu).symm
  · exact (hcase_even_odd t t l (by simp only [braceletPos]; omega) hw hu).symm
  · exact hcase_even_odd t t l (by simp only [braceletPos]; omega) hu hw

lemma circDist_nat_le_one {P a b : ℕ} [NeZero P]
    (h : Int.natAbs ((a : ℤ) - (b : ℤ)) ≤ 1) :
    circDist P (a : ZMod P) (b : ZMod P) ≤ 1 := by
  rw [circDist_sub_eq_zero_right]
  have hcast : ((a : ZMod P) - (b : ZMod P)) = (((a : ℤ) - (b : ℤ) : ℤ) : ZMod P) := by
    push_cast; rfl
  rw [hcast]
  exact (circDist_int_le_natAbs _).trans h

lemma circDist_braceletPos_le_one {r n : ℕ} (hn : 1 ≤ n) {u w : BraceletVert r n}
    (hadj : (braceletGraph r n).Adj u w) :
    circDist (2 * n + 1) (braceletPos u : ZMod (2 * n + 1)) (braceletPos w : ZMod (2 * n + 1)) ≤ 1 := by
  have : NeZero (2 * n + 1) := ⟨by omega⟩
  have hwrap : circDist (2 * n + 1) (0 : ZMod (2 * n + 1)) ((2 * n : ℕ) : ZMod (2 * n + 1)) ≤ 1 := by
    rw [circDist_sub_eq_zero_right]
    have h2n : ((2 * n : ℕ) : ZMod (2 * n + 1)) + 1 = 0 := by
      exact_mod_cast ZMod.natCast_self (2 * n + 1)
    have hsub : (0 : ZMod (2 * n + 1)) - ((2 * n : ℕ) : ZMod (2 * n + 1)) =
        ((1 : ℤ) : ZMod (2 * n + 1)) := by
      rw [Int.cast_one]
      linear_combination -h2n
    rw [hsub]
    exact circDist_int_le_natAbs 1
  rcases bracelet_adj_dichotomy hn hadj with
    ⟨l, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
    (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
    ⟨t, l₁, l₂, _, rfl, rfl⟩ |
    ⟨t₁, t₂, l, ht, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
    ⟨t, l, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact circDist_nat_le_one (by simp only [braceletPos]; omega)
  · exact circDist_nat_le_one (by simp only [braceletPos]; omega)
  · have hpos : braceletPos (BraceletVert.even ⟨n - 1, by omega⟩ : BraceletVert r n) = 2 * n := by
      simp only [braceletPos]; omega
    rw [hpos, show braceletPos (BraceletVert.root : BraceletVert r n) = 0 from rfl, Nat.cast_zero]
    exact hwrap
  · have hpos : braceletPos (BraceletVert.even ⟨n - 1, by omega⟩ : BraceletVert r n) = 2 * n := by
      simp only [braceletPos]; omega
    rw [hpos, show braceletPos (BraceletVert.root : BraceletVert r n) = 0 from rfl, Nat.cast_zero,
      circDist_comm]
    exact hwrap
  · exact circDist_nat_le_one (by simp only [braceletPos]; omega)
  · exact circDist_nat_le_one (by simp only [braceletPos]; omega)
  · exact circDist_nat_le_one (by simp only [braceletPos]; omega)
  · exact circDist_nat_le_one (by simp only [braceletPos]; omega)
  · exact circDist_nat_le_one (by simp only [braceletPos]; omega)

lemma circDist_zero_n {n : ℕ} (hn : 1 ≤ n) :
    circDist (2 * n + 1) (0 : ZMod (2 * n + 1)) (n : ZMod (2 * n + 1)) = n := by
  have : NeZero (2 * n + 1) := ⟨by omega⟩
  have h0v : (0 : ZMod (2 * n + 1)).val = 0 := ZMod.val_zero
  have hnv : (n : ZMod (2 * n + 1)).val = n := ZMod.val_natCast_of_lt (by omega)
  unfold circDist
  rw [sub_zero, hnv, val_sub_of_lt (by rw [h0v, hnv]; omega), h0v, hnv]
  omega

lemma circDist_walk_le_length {V : Type*} {H : SimpleGraph V} {P : ℕ} [NeZero P]
    (f : V → ZMod P) (hf : ∀ x y, H.Adj x y → circDist P (f x) (f y) ≤ 1)
    {u v : V} (p : H.Walk u v) :
    circDist P (f u) (f v) ≤ p.length := by
  induction p with
  | nil =>
    unfold circDist; simp
  | @cons x y z hadj q ih =>
    have h1 := hf x y hadj
    have htri := circDist_triangle (f x) (f y) (f z)
    simp only [SimpleGraph.Walk.length_cons]
    omega

end RemLXProof

open RemLXProof

/-- **Remark 3.3** (`rem:lx`): Luo–Xu diameter Ramsey lower bound `L_r(d) ≥ n` for every binary
good box `B(n^d)` and every `r ≥ 2`. -/
theorem rem_lx : stmt_rem_lx := by
  intro r n d hr hn _hd hgood
  obtain ⟨⟨_O, col, φ, hcol_symm, _hφ_root, hcol_adj⟩, _⟩ :=
    lem_bracelet_lift d r (fun _ => n) hr (fun _ => hn) hgood
  refine ⟨col, hcol_symm, fun i S H hH hnoCol => ?_⟩
  have hH_adj : ∀ u v : S, H.Adj u v → (braceletGraph r n).Adj (φ i u.1) (φ i v.1) :=
    fun u v huv => hcol_adj i u.1 v.1 (fun h => huv.ne (Subtype.ext h)) (hH u v huv)
  have hsurj : ∀ s₀ : ℕ, s₀ < 2 * n + 1 → ∃ u : S, braceletPos (φ i u.1) = s₀ := by
    intro s₀ hs₀
    by_contra hnone
    have hne : ∀ u : S, braceletPos (φ i u.1) ≠ s₀ := fun u hu => hnone ⟨u, hu⟩
    have hcol : H.Coloring (Fin r) :=
      SimpleGraph.Coloring.mk (fun u => beadColor hr s₀ (φ i u.1))
        (fun {u v} huv => beadColor_ne_of_adj hr hn hs₀ (hne u) (hne v) (hH_adj u v huv))
    exact hnoCol ⟨hcol⟩
  obtain ⟨u, hu⟩ := hsurj 0 (by omega)
  obtain ⟨v, hv⟩ := hsurj n (by omega)
  right
  refine ⟨u, v, fun p => ?_⟩
  have : NeZero (2 * n + 1) := ⟨by omega⟩
  have hwalk := circDist_walk_le_length (P := 2 * n + 1)
    (fun x : S => (braceletPos (φ i x.1) : ZMod (2 * n + 1)))
    (fun x y hxy => circDist_braceletPos_le_one hn (hH_adj x y hxy)) p
  rw [hu, hv, Nat.cast_zero, circDist_zero_n hn] at hwalk
  exact hwalk

end GoodBox
