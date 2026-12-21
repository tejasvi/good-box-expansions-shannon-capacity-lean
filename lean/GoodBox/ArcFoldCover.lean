import GoodBox.CorStrictSeq

/-!
# The `q`-fold arc cover of `E_{p/q}` and `Θ(E_{p/q}) ≤ p/q`

For `1 ≤ q ≤ p`, the arcs `{i, i + 1, …, i + q − 1} ⊆ ZMod p` are cliques of `E_{p/q} = fracGraph p q` covering every
vertex exactly `q` times, so their `p^d` products are cliques of `E_{p/q}^{⊠d}` covering every vertex `q^d` times. In
injective form: for an independent set `S` of `E_{p/q}^{⊠d}`, the map `(x, t) ↦ x − t` on `S × {0, …, q − 1}^d` is
injective (`card_mul_pow_le`). Two pairs with the same image give `x_i − y_i = t_i − s_i`, hence `d_p(x_i, y_i) < q`
(`circDist_lt_of_sub_eq`), so `x` and `y` are equal or adjacent in `E_{p/q}^{⊠d}`. Hence:

* `indepNum_mul_pow_le`: `α(E_{p/q}^{⊠d}) q^d ≤ p^d`;
* `shannonCap_fracGraph_le`: `Θ(E_{p/q}) ≤ p/q`;
* `shannonCap_fracGraph_rat_le`: `Θ(E_q) ≤ q` for rational `q ≥ 2` (`E_q = fracGraph q.num.toNat q.den`).
-/

namespace GoodBox
namespace ArcFold

open BraceletProof

/-- If `u − t = v − s` in `ZMod p` with `t, s < q ≤ p`, then `d_p(u, v) < q`. -/
theorem circDist_lt_of_sub_eq {p q : ℕ} [NeZero p] (hqp : q ≤ p) {u v : ZMod p} {t s : ℕ} (ht : t < q)
    (hs : s < q) (h : u - (t : ZMod p) = v - (s : ZMod p)) : circDist p u v < q := by
  have huv : u - v = (t : ZMod p) - (s : ZMod p) := by linear_combination h
  unfold circDist
  rcases le_total s t with hst | hts
  · have e : u - v = ((t - s : ℕ) : ZMod p) := by
      rw [Nat.cast_sub hst]
      exact huv
    have hval : (u - v).val = t - s := by
      rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    exact lt_of_le_of_lt (min_le_left _ _) (by omega)
  · have e : v - u = ((s - t : ℕ) : ZMod p) := by
      rw [Nat.cast_sub hts]
      linear_combination -huv
    have hval : (v - u).val = s - t := by
      rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    exact lt_of_le_of_lt (min_le_right _ _) (by omega)

/-- **The `q`-fold arc cover**: an independent set `S` of `E_{p/q}^{⊠d}` has `|S| q^d ≤ p^d`. -/
theorem card_mul_pow_le {p q d : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p) (S : Finset (Fin d → ZMod p))
    (hS : (strongPow (fracGraph p q) d).IsIndepSet (S : Set (Fin d → ZMod p))) :
    S.card * q ^ d ≤ p ^ d := by
  have : NeZero p := ⟨by omega⟩
  classical
  let F : (Fin d → ZMod p) × (Fin d → Fin q) → (Fin d → ZMod p) :=
    fun xt i => xt.1 i - ((xt.2 i : ℕ) : ZMod p)
  have hinj : Set.InjOn F ((S ×ˢ (Finset.univ : Finset (Fin d → Fin q)) : Finset _) : Set _) := by
    rintro ⟨x, t⟩ hxt ⟨y, s⟩ hys hF
    have hx : x ∈ S := (Finset.mem_product.mp (Finset.mem_coe.mp hxt)).1
    have hy : y ∈ S := (Finset.mem_product.mp (Finset.mem_coe.mp hys)).1
    have hcoord : ∀ i, x i - ((t i : ℕ) : ZMod p) = y i - ((s i : ℕ) : ZMod p) := fun i => congrFun hF i
    have hxy : x = y := by
      by_contra hne
      have hadj : (strongPow (fracGraph p q) d).Adj x y := by
        refine ⟨hne, fun i => ?_⟩
        by_cases hi : x i = y i
        · exact Or.inl hi
        · exact Or.inr ⟨hi, circDist_lt_of_sub_eq hqp (t i).isLt (s i).isLt (hcoord i)⟩
      exact hS hx hy hne hadj
    subst hxy
    have hts : t = s := by
      funext i
      have h1 : ((t i : ℕ) : ZMod p) = ((s i : ℕ) : ZMod p) := by
        have h2 := hcoord i
        linear_combination -h2
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
      exact Fin.ext h1
    rw [hts]
  have hcard := Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Fin d → ZMod p))) F
    (fun x _ => by simp) hinj
  simpa only [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_pi, Finset.prod_const,
    Fintype.card_fin, ZMod.card] using hcard

/-- `α(E_{p/q}^{⊠d}) q^d ≤ p^d` for `1 ≤ q ≤ p`. -/
theorem indepNum_mul_pow_le {p q d : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p) :
    indepNum (strongPow (fracGraph p q) d) * q ^ d ≤ p ^ d := by
  have : NeZero p := ⟨by omega⟩
  obtain ⟨S, hS, hind⟩ := Nat.sSup_mem
    (s := {n : ℕ | ∃ S : Finset (Fin d → ZMod p), S.card = n ∧
      (strongPow (fracGraph p q) d).IsIndepSet (S : Set (Fin d → ZMod p))})
    ⟨0, ∅, rfl, by simp⟩ (bddAbove_indepSet_cards _)
  have e : indepNum (strongPow (fracGraph p q) d) = S.card := hS.symm
  rw [e]
  exact card_mul_pow_le hq hqp S hind

/-- **`Θ(E_{p/q}) ≤ p/q`** for `1 ≤ q ≤ p`. -/
theorem shannonCap_fracGraph_le {p q : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p) :
    shannonCap (fracGraph p q) ≤ (p : ℝ) / q := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  unfold shannonCap
  refine csSup_le ⟨_, 1, le_rfl, rfl⟩ ?_
  rintro r ⟨d, hd, rfl⟩
  have hcount := indepNum_mul_pow_le (d := d) hq hqp
  have h1 : ((indepNum (strongPow (fracGraph p q) d) : ℕ) : ℝ) ≤ ((p : ℝ) / q) ^ d := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    exact_mod_cast hcount
  calc ((indepNum (strongPow (fracGraph p q) d) : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ))
      ≤ (((p : ℝ) / q) ^ d) ^ ((1 : ℝ) / (d : ℝ)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (by positivity)
    _ = (p : ℝ) / q := by rw [one_div, Real.pow_rpow_inv_natCast (by positivity) (by omega)]

/-- **`Θ(E_q) ≤ q`** for rational `q ≥ 2`. -/
theorem shannonCap_fracGraph_rat_le {q : ℚ} (hq : (2 : ℚ) ≤ q) :
    shannonCap (fracGraph q.num.toNat q.den) ≤ (q : ℝ) := by
  obtain ⟨_, hd, hcast⟩ := StrictSeqProof.rat_ge_two_num_den hq
  have hd0 : (0 : ℝ) < q.den := by exact_mod_cast hd
  have hle : q.den ≤ q.num.toNat := by
    have h2 : (2 : ℝ) ≤ (q.num.toNat : ℝ) / (q.den : ℝ) := by
      rw [← hcast]
      exact_mod_cast hq
    rw [le_div_iff₀ hd0] at h2
    have h3 : (q.den : ℝ) ≤ q.num.toNat := by linarith
    exact_mod_cast h3
  rw [hcast]
  exact shannonCap_fracGraph_le hd hle

end ArcFold
end GoodBox
