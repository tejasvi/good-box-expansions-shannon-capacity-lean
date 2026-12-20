import GoodBox.ZhuRec
import Mathlib.Tactic.NormNum

/-!
# Section 2 (Theorem 2.4): good-box dimension, Shannon capacity, and multicolor Ramsey bound

Proves `GoodBox.thm_zhu_main_of` (Theorem 2.4), combining the good-box tree construction,
the graph isomorphism `fracGraph (2n + 1) n ≃ oddCycleComp n`, the Shannon capacity lower bound,
the multicolor odd-cycle-free edge coloring, and parts (2)–(4) from `ZhuRec.lean`.
-/

namespace GoodBox

namespace ZhuProof

/-! ### Part 1a: Good-box construction for `redD n` -/

lemma cTop_ge_two_mul_aux {a t : ℕ} (ha : 1 ≤ a) (ht : 2 ≤ t) : 2 * a ≤ cTop a t := by
  unfold cTop
  rw [Nat.le_div_iff_mul_le (by omega)]
  have h1 : 2 * a * (t - 1) + 2 * a = 2 * t * a := by
    calc 2 * a * (t - 1) + 2 * a = 2 * a * (t - 1 + 1) := by ring
      _ = 2 * a * t := by rw [Nat.sub_add_cancel (by omega)]
      _ = 2 * t * a := by ring
  omega

lemma gRec_achieves {n a : ℕ} (ha : 1 ≤ a) (hlt : a < n) :
    gRec n a = gRec n (a + 1) + gRec n (2 * a) ∨
    ∃ t : ℕ, 2 ≤ t ∧
      gRec n a =
        gRec n (a + t) + (∑ j ∈ Finset.range t, gRec n (2 * a + 2 * j + 1)) + gRec n (cTop a t) := by
  rw [gRec_of_lt ha hlt]
  set A := gRec n (a + 1) + gRec n (2 * a)
  set S := (Finset.Icc 2 (max 2 (n - a))).attach
  have hne : S.Nonempty :=
    ⟨⟨2, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩⟩, Finset.mem_attach _ _⟩
  set f : {x // x ∈ Finset.Icc 2 (max 2 (n - a))} → ℕ := fun x =>
    gRec n (a + x.1) + (∑ j ∈ Finset.range x.1, gRec n (2 * a + 2 * j + 1)) + gRec n (cTop a x.1)
  rcases le_total A (S.inf' hne f) with hAB | hBA
  · exact Or.inl (min_eq_left hAB)
  · right
    obtain ⟨⟨t, ht⟩, _, hfeq⟩ := Finset.exists_mem_eq_inf' hne f
    exact ⟨t, (Finset.mem_Icc.mp ht).1, (min_eq_right hBA).trans hfeq⟩

/-- Repeatedly expanding coordinates strictly below `n` using `lem_comp`, `zhu_two_expansion`,
and `prop_psi_mt`, then applying downward closure `hDown`, converts any good box `ns` into the
uniform good box `B(n, …, n)` of dimension `∑ i, gRec n (ns i)`. -/
lemma isGoodBox_expand_all (hDown : stmt_lem_kary_down) {n : ℕ} (hn : 1 ≤ n) :
    ∀ M : ℕ, 1 ≤ M → ∀ (d : ℕ) (ns : Fin d → ℕ),
      (∀ i, M ≤ ns i) → IsGoodBox ns →
      IsGoodBox (fun _ : Fin (∑ i : Fin d, gRec n (ns i)) => n) := by
  suffices h : ∀ k M, n - M = k → 1 ≤ M → ∀ (d : ℕ) (ns : Fin d → ℕ),
      (∀ i, M ≤ ns i) → IsGoodBox ns →
      IsGoodBox (fun _ : Fin (∑ i : Fin d, gRec n (ns i)) => n) from
    fun M hM => h (n - M) M rfl hM
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro M hk hM
    by_cases hMn : n ≤ M
    · intro d ns hge hgood
      have hsum : ∑ i : Fin d, gRec n (ns i) = d := by
        have h1 : ∀ i : Fin d, gRec n (ns i) = 1 := fun i => gRec_of_ge (by have := hge i; omega)
        simp [h1]
      have hdown : IsGoodBox (fun _ : Fin d => n) :=
        hDown 2 d ns (fun _ => n) le_rfl (fun i => ⟨hn, by have := hge i; omega⟩) hgood
      exact isGoodBox_reindex (finCongr hsum) hdown
    · have hMlt : M < n := by omega
      suffices hc : ∀ c (d : ℕ) (ns : Fin d → ℕ),
          (∑ i : Fin d, if ns i = M then 1 else 0) = c →
          (∀ i, M ≤ ns i) → IsGoodBox ns →
          IsGoodBox (fun _ : Fin (∑ i : Fin d, gRec n (ns i)) => n) from
        fun d ns hge hgood => hc _ d ns rfl hge hgood
      intro c
      induction c with
      | zero =>
        intro d ns hcnt hge hgood
        have hge' : ∀ i : Fin d, M + 1 ≤ ns i := by
          intro i
          have h0 : (if ns i = M then 1 else 0) = 0 := by
            have := Finset.sum_eq_zero_iff.mp hcnt i (Finset.mem_univ i)
            exact this
          have hne : ns i ≠ M := by
            intro heq; simp [heq] at h0
          have := hge i; omega
        exact ih (n - (M + 1)) (by omega) (M + 1) rfl (by omega) d ns hge' hgood
      | succ c ihc =>
        intro d ns hcnt hge hgood
        have hex : ∃ i₀ : Fin d, ns i₀ = M := by
          by_contra hno
          push Not at hno
          have h0 : ∑ i : Fin d, (if ns i = M then 1 else 0) = 0 :=
            Finset.sum_eq_zero fun i _ => by simp [hno i]
          omega
        obtain ⟨i₀, hi₀⟩ := hex
        cases d with
        | zero => exact Fin.elim0 i₀
        | succ r =>
          let e : Fin (r + 1) ≃ Fin (r + 1) := Equiv.swap (Fin.last r) i₀
          let ns' : Fin (r + 1) → ℕ := ns ∘ e
          have hgood' : IsGoodBox ns' := isGoodBox_reindex e hgood
          have hlast : ns' (Fin.last r) = M := by simp [ns', e, hi₀]
          have hge' : ∀ i, M ≤ ns' i := fun i => hge (e i)
          have hsum_e : ∑ i : Fin (r + 1), gRec n (ns' i) = ∑ i : Fin (r + 1), gRec n (ns i) :=
            Equiv.sum_comp e (fun i => gRec n (ns i))
          have hcnt_e : (∑ i : Fin (r + 1), if ns' i = M then 1 else 0) = c + 1 := by
            rw [← hcnt]
            exact Equiv.sum_comp e (fun i => if ns i = M then 1 else 0)
          have hcnt_init : (∑ i : Fin r, if ns' i.castSucc = M then 1 else 0) = c := by
            rw [Fin.sum_univ_castSucc, hlast] at hcnt_e
            simp only [↓reduceIte] at hcnt_e
            omega
          have hstep : ∀ (m : ℕ) (as : Fin m → ℕ), 1 ≤ m →
              (∀ j, M + 1 ≤ as j) → IsExpansion M as →
              (∑ j : Fin m, gRec n (as j)) = gRec n M →
              IsGoodBox (fun _ : Fin (∑ i : Fin (r + 1), gRec n (ns i)) => n) := by
            intro m as hm has_ge hexp has_sum
            let ns'' : Fin (r + m) → ℕ := Fin.append (fun i : Fin r => ns' i.castSucc) as
            have hgood'' : IsGoodBox ns'' :=
              lem_comp r m ns' as hm (fun i => by have := hge' i; omega)
                (fun j => by have := has_ge j; omega) hgood' (hlast.symm ▸ hexp)
            have hge'' : ∀ i : Fin (r + m), M ≤ ns'' i := by
              intro i
              refine Fin.addCases (fun a => ?_) (fun b => ?_) i
              · simp only [ns'', Fin.append_left]; exact hge' a.castSucc
              · simp only [ns'', Fin.append_right]; have := has_ge b; omega
            have hcnt'' : (∑ i : Fin (r + m), if ns'' i = M then 1 else 0) = c := by
              rw [Fin.sum_univ_add]
              have hleft : (∑ i : Fin r, if ns'' (Fin.castAdd m i) = M then 1 else 0) = c := by
                simpa only [ns'', Fin.append_left] using hcnt_init
              have hright : (∑ j : Fin m, if ns'' (Fin.natAdd r j) = M then 1 else 0) = 0 := by
                refine Finset.sum_eq_zero fun j _ => ?_
                simp only [ns'', Fin.append_right]
                have := has_ge j
                simp [show as j ≠ M by omega]
              omega
            have hsum'' : (∑ i : Fin (r + m), gRec n (ns'' i)) =
                ∑ i : Fin (r + 1), gRec n (ns i) := by
              rw [Fin.sum_univ_add, ← hsum_e, Fin.sum_univ_castSucc, hlast]
              have hleft : (∑ i : Fin r, gRec n (ns'' (Fin.castAdd m i))) =
                  ∑ i : Fin r, gRec n (ns' i.castSucc) := by
                simp only [ns'', Fin.append_left]
              have hright : (∑ j : Fin m, gRec n (ns'' (Fin.natAdd r j))) = gRec n M := by
                simpa only [ns'', Fin.append_right] using has_sum
              omega
            have hres := ihc (r + m) ns'' hcnt'' hge'' hgood''
            exact isGoodBox_reindex (finCongr hsum''.symm) hres
          rcases gRec_achieves hM hMlt with h2 | ⟨t, ht2, hgt⟩
          · let as : Fin 2 → ℕ := fun j => if j.1 = 0 then M + 1 else 2 * M
            refine hstep 2 as (by omega) (fun j => ?_) (zhu_two_expansion M hM) ?_
            · dsimp only [as]; split_ifs <;> omega
            · rw [Fin.sum_univ_two]
              simp only [as, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
              exact h2.symm
          · let as : Fin (t + 2) → ℕ := fun idx =>
              if idx.1 = 0 then M + t
              else if idx.1 ≤ t then 2 * M + 2 * (idx.1 - 1) + 1
              else cTop M t
            refine hstep (t + 2) as (by omega) (fun idx => ?_) (prop_psi_mt M t hM ht2) ?_
            · dsimp only [as]
              split_ifs
              · omega
              · omega
              · have := cTop_ge_two_mul_aux hM ht2; omega
            · rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
              have hlast_as : as (Fin.last (t + 1)) = cTop M t := by
                simp only [as, Fin.val_last, show t + 1 ≠ 0 by omega,
                  show ¬ t + 1 ≤ t by omega, ↓reduceIte]
              have hzero_as : as (0 : Fin (t + 1)).castSucc = M + t := by
                simp only [as, Fin.val_castSucc, Fin.val_zero, ↓reduceIte]
              have hmid : (∑ j : Fin t, gRec n (as j.succ.castSucc)) =
                  ∑ j ∈ Finset.range t, gRec n (2 * M + 2 * j + 1) := by
                rw [← Fin.sum_univ_eq_sum_range]
                refine Finset.sum_congr rfl fun j _ => ?_
                have hval : as j.succ.castSucc = 2 * M + 2 * j.1 + 1 := by
                  simp only [as, Fin.val_castSucc, Fin.val_succ, show j.1 + 1 ≠ 0 by omega,
                    show j.1 + 1 ≤ t by omega, ↓reduceIte, Nat.add_sub_cancel]
                rw [hval]
              rw [hlast_as, hzero_as, hmid, hgt]

lemma isGoodBox_const_redD (hDown : stmt_lem_kary_down) {n : ℕ} (hn : 1 ≤ n) :
    IsGoodBox (fun _ : Fin (redD n) => n) := by
  have h := isGoodBox_expand_all hDown hn 1 le_rfl 1 (fun _ => 1) (fun _ => le_rfl) isGoodBox_one
  have hsum : (∑ _ : Fin 1, gRec n 1) = redD n := by simp [redD]
  exact isGoodBox_reindex (finCongr hsum.symm) h

/-! ### Part 1b: Graph isomorphism `fracGraph (2n + 1) n ≃ oddCycleComp n` -/

lemma indepNum_eq_of_adj_equiv {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : V ≃ W) (hadj : ∀ u v, G.Adj u v ↔ H.Adj (e u) (e v)) :
    indepNum G = indepNum H := by
  unfold indepNum
  congr 1
  ext k
  constructor
  · rintro ⟨S, hcard, hind⟩
    refine ⟨S.map e.toEmbedding, by simp [hcard], ?_⟩
    intro x hx y hy hxy
    simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image] at hx hy
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    rw [← hadj]
    exact hind hu hv fun huv => hxy (congrArg e huv)
  · rintro ⟨T, hcard, hind⟩
    refine ⟨T.map e.symm.toEmbedding, by simp [hcard], ?_⟩
    intro u hu v hv huv
    simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image] at hu hv
    obtain ⟨x, hx, rfl⟩ := hu
    obtain ⟨y, hy, rfl⟩ := hv
    rw [hadj, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hind hx hy fun hxy => huv (congrArg e.symm hxy)

lemma zmod_val_neg_of_ne_zero {p : ℕ} (hp : 1 ≤ p) {x : ZMod p} (hx : x ≠ 0) :
    (-x).val = p - x.val := by
  have : NeZero p := ⟨by omega⟩
  have h1 : 0 < x.val := Nat.pos_of_ne_zero fun h0 => hx (by rw [← ZMod.natCast_zmod_val x, h0, Nat.cast_zero])
  have h2 : x.val < p := ZMod.val_lt x
  have hneg : -x ≠ 0 := neg_ne_zero.mpr hx
  have h3 : 0 < (-x).val := Nat.pos_of_ne_zero fun h0 => hneg (by rw [← ZMod.natCast_zmod_val (-x), h0, Nat.cast_zero])
  have h4 : (-x).val < p := ZMod.val_lt (-x)
  have hadd : (x.val + (-x).val) % p = 0 := by
    rw [← ZMod.val_add, add_neg_cancel, ZMod.val_zero]
  have hlt2 : x.val + (-x).val < 2 * p := by omega
  have hdvd : p ∣ x.val + (-x).val := Nat.dvd_of_mod_eq_zero hadd
  obtain ⟨q, hq⟩ := hdvd
  have hq1 : q = 1 := by
    by_contra hqne
    rcases lt_or_gt_of_ne hqne with hlt | hgt
    · have : q = 0 := by omega
      subst this; omega
    · have : 2 ≤ q := by omega
      have : p * 2 ≤ p * q := Nat.mul_le_mul_left p this
      omega
  subst hq1; omega

lemma circDist_eq_one_iff {p : ℕ} (hp : 3 ≤ p) (u v : ZMod p) :
    circDist p u v = 1 ↔ u - v = 1 ∨ u - v = -1 := by
  have : NeZero p := ⟨by omega⟩
  have h1val : (1 : ZMod p).val = 1 := by
    simpa using ZMod.val_natCast_of_lt (by omega : 1 < p)
  have h1ne : (1 : ZMod p) ≠ 0 := by
    intro h0; have := congrArg ZMod.val h0; rw [h1val, ZMod.val_zero] at this; omega
  have hm1val : (-1 : ZMod p).val = p - 1 := by
    rw [zmod_val_neg_of_ne_zero (by omega) h1ne, h1val]
  unfold circDist
  have hvu : v - u = -(u - v) := by ring
  rw [hvu]
  constructor
  · intro hmin
    have hcases : (u - v).val = 1 ∨ (-(u - v)).val = 1 := by
      rcases min_cases (u - v).val (-(u - v)).val with ⟨heq, _⟩ | ⟨heq, _⟩
      · left; omega
      · right; omega
    rcases hcases with hv1 | hnv1
    · left
      have := ZMod.natCast_zmod_val (u - v)
      rw [hv1] at this; simpa using this.symm
    · right
      have := ZMod.natCast_zmod_val (-(u - v))
      rw [hnv1] at this
      have hneg1 : -(u - v) = 1 := by simpa using this.symm
      calc u - v = -(-(u - v)) := (neg_neg _).symm
        _ = -1 := by rw [hneg1]
  · rintro (h1 | hm1)
    · rw [h1, h1val, hm1val]; omega
    · rw [hm1, neg_neg, h1val, hm1val]; omega

lemma fracGraph_adj_iff_oddCycleComp {n : ℕ} (hn : 1 ≤ n) :
    ∃ e : ZMod (2 * n + 1) ≃ ZMod (2 * n + 1),
      ∀ u v, (fracGraph (2 * n + 1) n).Adj u v ↔ (oddCycleComp n).Adj (e u) (e v) := by
  have h2inv : (2 : ZMod (2 * n + 1)) * ((n + 1 : ℕ) : ZMod (2 * n + 1)) = 1 := by
    have hnat : (2 * (n + 1) : ℕ) = (2 * n + 1) + 1 := by omega
    have hcast : ((2 * (n + 1) : ℕ) : ZMod (2 * n + 1)) = 1 := by
      rw [hnat, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
    simpa [Nat.cast_mul] using hcast
  let e : ZMod (2 * n + 1) ≃ ZMod (2 * n + 1) :=
    { toFun := fun x => 2 * x
      invFun := fun y => ((n + 1 : ℕ) : ZMod (2 * n + 1)) * y
      left_inv := fun x => by
        calc ((n + 1 : ℕ) : ZMod (2 * n + 1)) * (2 * x)
            = (2 * ((n + 1 : ℕ) : ZMod (2 * n + 1))) * x := by ring
          _ = 1 * x := by rw [h2inv]
          _ = x := one_mul x
      right_inv := fun y => by
        calc 2 * (((n + 1 : ℕ) : ZMod (2 * n + 1)) * y)
            = (2 * ((n + 1 : ℕ) : ZMod (2 * n + 1))) * y := by ring
          _ = 1 * y := by rw [h2inv]
          _ = y := one_mul y }
  refine ⟨e, fun u v => ?_⟩
  simp only [fracGraph, oddCycleComp]
  have h2n : (2 : ZMod (2 * n + 1)) * (n : ZMod (2 * n + 1)) = -1 := by
    have hself : ((2 * n + 1 : ℕ) : ZMod (2 * n + 1)) = 0 := ZMod.natCast_self _
    push_cast at hself
    calc (2 : ZMod (2 * n + 1)) * (n : ZMod (2 * n + 1))
        = (2 * (n : ZMod (2 * n + 1)) + 1) - 1 := by ring
      _ = 0 - 1 := by rw [hself]
      _ = -1 := by ring
  have hne_iff : u ≠ v ↔ e u ≠ e v := e.injective.ne_iff.symm
  refine ⟨fun ⟨huv, hlt⟩ => ⟨hne_iff.mp huv, ?_⟩, fun ⟨heuv, hne1⟩ => ⟨hne_iff.mpr heuv, ?_⟩⟩
  · rw [ne_eq, circDist_eq_one_iff (by omega : 3 ≤ 2 * n + 1)]
    have hsub : e u - e v = 2 * (u - v) := by simp [e]; ring
    rw [hsub]
    rintro (h1 | hm1)
    · have hxn : u - v = -(n : ZMod (2 * n + 1)) := by
        apply e.injective
        change 2 * (u - v) = 2 * -(n : ZMod (2 * n + 1))
        rw [mul_neg, h2n, neg_neg, h1]
      have hnval : (n : ZMod (2 * n + 1)).val = n := ZMod.val_natCast_of_lt (by omega)
      have hvval : (v - u).val = n := by
        have : v - u = (n : ZMod (2 * n + 1)) := by rw [← neg_sub, hxn, neg_neg]
        rw [this, hnval]
      have huval : (u - v).val = n + 1 := by
        rw [hxn, zmod_val_neg_of_ne_zero (by omega) (by
          intro h0; have := congrArg ZMod.val h0; rw [hnval, ZMod.val_zero] at this; omega),
          hnval]
        omega
      unfold circDist at hlt; omega
    · have hxn : u - v = (n : ZMod (2 * n + 1)) := by
        apply e.injective
        change 2 * (u - v) = 2 * (n : ZMod (2 * n + 1))
        rw [h2n, hm1]
      have hnval : (n : ZMod (2 * n + 1)).val = n := ZMod.val_natCast_of_lt (by omega)
      have huval : (u - v).val = n := by rw [hxn, hnval]
      have hvval : (v - u).val = n + 1 := by
        have : v - u = -(n : ZMod (2 * n + 1)) := by rw [← neg_sub, hxn]
        rw [this, zmod_val_neg_of_ne_zero (by omega) (by
          intro h0; have := congrArg ZMod.val h0; rw [hnval, ZMod.val_zero] at this; omega),
          hnval]
        omega
      unfold circDist at hlt; omega
  · have huv : u ≠ v := hne_iff.mpr heuv
    have hsub_ne : u - v ≠ 0 := sub_ne_zero.mpr huv
    have hvval : (v - u).val = 2 * n + 1 - (u - v).val := by
      have : v - u = -(u - v) := by ring
      rw [this, zmod_val_neg_of_ne_zero (by omega) hsub_ne]
    have hlt_p : (u - v).val < 2 * n + 1 := ZMod.val_lt _
    have hpos : 0 < (u - v).val :=
      Nat.pos_of_ne_zero fun h0 => hsub_ne (by rw [← ZMod.natCast_zmod_val (u - v), h0, Nat.cast_zero])
    rw [ne_eq, circDist_eq_one_iff (by omega : 3 ≤ 2 * n + 1)] at hne1
    have hsub : e u - e v = 2 * (u - v) := by simp [e]; ring
    rw [hsub] at hne1
    push Not at hne1
    have hne_n : (u - v).val ≠ n := by
      intro hval
      have hcast : u - v = (n : ZMod (2 * n + 1)) := by
        rw [← ZMod.natCast_zmod_val (u - v), hval]
      exact hne1.2 (by rw [hcast, h2n])
    have hne_n1 : (u - v).val ≠ n + 1 := by
      intro hval
      have hcast : u - v = -(n : ZMod (2 * n + 1)) := by
        have hv1 : (v - u).val = n := by omega
        have : v - u = (n : ZMod (2 * n + 1)) := by rw [← ZMod.natCast_zmod_val (v - u), hv1]
        calc u - v = -(v - u) := by ring
          _ = -(n : ZMod (2 * n + 1)) := by rw [this]
      exact hne1.1 (by rw [hcast, mul_neg, h2n, neg_neg])
    unfold circDist; omega

lemma indepNum_oddCycleComp_ge (hLink : stmt_lem_kary_link) (hDown : stmt_lem_kary_down)
    {n : ℕ} (hn : 1 ≤ n) :
    2 ^ redD n + 1 ≤ indepNum (strongPow (oddCycleComp n) (redD n)) := by
  have hgood := isGoodBox_const_redD hDown hn
  have hfrac := hLink 2 (redD n) (fun _ => n) le_rfl (fun _ => hn) hgood
  obtain ⟨e, he⟩ := fracGraph_adj_iff_oddCycleComp hn
  let E : (Fin (redD n) → ZMod (2 * n + 1)) ≃ (Fin (redD n) → ZMod (2 * n + 1)) :=
    Equiv.piCongrRight (fun _ => e)
  have hEq : indepNum (strongProdFam (fun _ : Fin (redD n) => fracGraph (2 * n + 1) n)) =
      indepNum (strongPow (oddCycleComp n) (redD n)) := by
    refine indepNum_eq_of_adj_equiv E fun u v => ?_
    simp only [strongPow, strongProdFam, E, Equiv.piCongrRight_apply]
    constructor
    · rintro ⟨huv, hcoord⟩
      refine ⟨fun h => huv (E.injective h), fun i => ?_⟩
      rcases hcoord i with hi | hi
      · exact Or.inl (congrArg e hi)
      · exact Or.inr ((he _ _).mp hi)
    · rintro ⟨huv, hcoord⟩
      refine ⟨fun h => huv (by rw [h]), fun i => ?_⟩
      rcases hcoord i with hi | hi
      · exact Or.inl (e.injective hi)
      · exact Or.inr ((he _ _).mpr hi)
  omega

/-! ### Part 1c: Shannon capacity lower bound -/

lemma shannonCap_oddCycleComp_ge {n d N : ℕ} (hd : 1 ≤ d)
    (hind : N ≤ indepNum (strongPow (oddCycleComp n) d)) :
    (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤ shannonCap (oddCycleComp n) := by
  have hpow_le : (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤
      (indepNum (strongPow (oddCycleComp n) d) : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
    Real.rpow_le_rpow (Nat.cast_nonneg N) (by exact_mod_cast hind) (by positivity)
  refine le_trans hpow_le (le_csSup ?_ ⟨d, hd, rfl⟩)
  refine ⟨((2 * n + 1 : ℕ) : ℝ), ?_⟩
  rintro r ⟨k, hk, rfl⟩
  have hind_ub : indepNum (strongPow (oddCycleComp n) k) ≤ (2 * n + 1) ^ k := by
    refine csSup_le ⟨0, ∅, rfl, by simp [SimpleGraph.IsIndepSet]⟩ ?_
    rintro m ⟨S, rfl, _⟩
    calc S.card ≤ Fintype.card (Fin k → ZMod (2 * n + 1)) := Finset.card_le_univ S
      _ = (2 * n + 1) ^ k := by simp [ZMod.card]
  have h1 : (indepNum (strongPow (oddCycleComp n) k) : ℝ) ^ ((1 : ℝ) / (k : ℝ)) ≤
      (((2 * n + 1 : ℕ) : ℝ) ^ k) ^ ((1 : ℝ) / (k : ℝ)) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hind_ub) (by positivity)
  have h2 : (((2 * n + 1 : ℕ) : ℝ) ^ k) ^ ((1 : ℝ) / (k : ℝ)) = ((2 * n + 1 : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
      mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
  linarith

/-! ### Part 1d: Multicolor odd-cycle-free coloring -/

lemma sum_pm_one_mod_two (δ : ℕ → ℤ) (hδ : ∀ k, δ k = 1 ∨ δ k = -1) :
    ∀ m : ℕ, (∑ k ∈ Finset.range m, δ k) % 2 = (m : ℤ) % 2 := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    rcases hδ m with h | h <;> rw [h] <;> omega

lemma no_oddCycle_hom_to_oddCycle {n : ℕ} (hn : 2 ≤ n)
    (h : ZMod (2 * n - 1) → ZMod (2 * n + 1))
    (hh : ∀ u v : ZMod (2 * n - 1), circDist (2 * n - 1) u v = 1 →
      circDist (2 * n + 1) (h u) (h v) = 1) : False := by
  let m := 2 * n - 1
  have : NeZero m := ⟨by omega⟩
  have hstep : ∀ k : ℕ,
      h ((k + 1 : ℕ) : ZMod m) - h (k : ZMod m) = 1 ∨
      h ((k + 1 : ℕ) : ZMod m) - h (k : ZMod m) = -1 := by
    intro k
    rw [← circDist_eq_one_iff (by omega : 3 ≤ 2 * n + 1)]
    apply hh
    rw [circDist_eq_one_iff (by omega : 3 ≤ m)]
    left; push_cast; ring
  let δ : ℕ → ℤ := fun k =>
    if h ((k + 1 : ℕ) : ZMod m) - h (k : ZMod m) = 1 then 1 else -1
  have hδ_pm : ∀ k, δ k = 1 ∨ δ k = -1 := fun k => by dsimp only [δ]; split_ifs <;> simp
  have hδ_cast : ∀ k, ((δ k : ℤ) : ZMod (2 * n + 1)) =
      h ((k + 1 : ℕ) : ZMod m) - h (k : ZMod m) := by
    intro k
    dsimp only [δ]
    split_ifs with h1
    · rw [h1, Int.cast_one]
    · rcases hstep k with h1' | hm1
      · exact absurd h1' h1
      · rw [hm1, Int.cast_neg, Int.cast_one]
  set S : ℤ := ∑ k ∈ Finset.range m, δ k
  have hS_mod0 : (S : ZMod (2 * n + 1)) = 0 := by
    simp only [S, Int.cast_sum]
    have hcongr : (∑ k ∈ Finset.range m, ((δ k : ℤ) : ZMod (2 * n + 1))) =
        ∑ k ∈ Finset.range m, (h ((k + 1 : ℕ) : ZMod m) - h (k : ZMod m)) :=
      Finset.sum_congr rfl fun k _ => hδ_cast k
    rw [hcongr, Finset.sum_range_sub (fun k => h (k : ZMod m)) m,
      ZMod.natCast_self m, Nat.cast_zero, sub_self]
  have hdvd : ((2 * n + 1 : ℕ) : ℤ) ∣ S := (ZMod.intCast_zmod_eq_zero_iff_dvd S (2 * n + 1)).mp hS_mod0
  have hS_le : S ≤ (m : ℤ) := by
    calc S = ∑ k ∈ Finset.range m, δ k := rfl
      _ ≤ ∑ _k ∈ Finset.range m, (1 : ℤ) := Finset.sum_le_sum fun k _ => by
          rcases hδ_pm k with h1 | hm1 <;> omega
      _ = (m : ℤ) := by simp
  have hS_ge : -(m : ℤ) ≤ S := by
    calc -(m : ℤ) = ∑ _k ∈ Finset.range m, (-1 : ℤ) := by simp
      _ ≤ ∑ k ∈ Finset.range m, δ k := Finset.sum_le_sum fun k _ => by
          rcases hδ_pm k with h1 | hm1 <;> omega
      _ = S := rfl
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : q = 0 := by
    have hm_lt : (m : ℤ) < (2 * n + 1 : ℕ) := by omega
    by_contra hqne
    rcases lt_or_gt_of_ne hqne with hlt | hgt
    · have : q ≤ -1 := by omega
      have : ((2 * n + 1 : ℕ) : ℤ) * q ≤ ((2 * n + 1 : ℕ) : ℤ) * (-1) :=
        mul_le_mul_of_nonneg_left this (by positivity)
      omega
    · have : 1 ≤ q := by omega
      have : ((2 * n + 1 : ℕ) : ℤ) * 1 ≤ ((2 * n + 1 : ℕ) : ℤ) * q :=
        mul_le_mul_of_nonneg_left this (by positivity)
      omega
  have hS0 : S = 0 := by rw [hq, hq0, mul_zero]
  have hpar := sum_pm_one_mod_two δ hδ_pm m
  have hm_odd : (m : ℤ) % 2 = 1 := by omega
  omega

lemma hasOddCycleFreeColoring_of_indepNum {d n N : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n) (hN : 1 ≤ N)
    (hind : N ≤ indepNum (strongPow (oddCycleComp n) d)) :
    HasOddCycleFreeColoring d n N := by
  have hexS : ∃ S : Finset (Fin d → ZMod (2 * n + 1)),
      (strongPow (oddCycleComp n) d).IsIndepSet (S : Set _) ∧ N ≤ S.card := by
    by_contra hno
    push Not at hno
    have hle : indepNum (strongPow (oddCycleComp n) d) ≤ N - 1 := by
      refine csSup_le ⟨0, ∅, rfl, by simp [SimpleGraph.IsIndepSet]⟩ ?_
      rintro k ⟨S, rfl, hindS⟩
      have := hno S hindS; omega
    omega
  obtain ⟨S, hindS, hcard⟩ := hexS
  let g : Fin N → (Fin d → ZMod (2 * n + 1)) := fun u =>
    (S.equivFin.symm (Fin.castLE hcard u)).1
  have hg_mem : ∀ u, g u ∈ S := fun u => (S.equivFin.symm (Fin.castLE hcard u)).2
  have hg_inj : Function.Injective g := by
    intro u v huv
    have h1 : S.equivFin.symm (Fin.castLE hcard u) = S.equivFin.symm (Fin.castLE hcard v) :=
      Subtype.ext huv
    have h2 : Fin.castLE hcard u = Fin.castLE hcard v := S.equivFin.symm.injective h1
    exact Fin.ext (by simpa [Fin.castLE] using congrArg Fin.val h2)
  let badSet : Fin N → Fin N → Finset (Fin d) := fun u v =>
    Finset.univ.filter (fun i : Fin d => circDist (2 * n + 1) (g u i) (g v i) = 1)
  have hbad_symm : ∀ u v, badSet u v = badSet v u := by
    intro u v
    ext i
    simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and]
    unfold circDist
    rw [min_comm]
  have hbad_ne : ∀ u v, u ≠ v → (badSet u v).Nonempty := by
    intro u v huv
    have hnotadj : ¬ (strongPow (oddCycleComp n) d).Adj (g u) (g v) :=
      hindS (hg_mem u) (hg_mem v) (hg_inj.ne huv)
    simp only [strongPow, strongProdFam, oddCycleComp] at hnotadj
    push Not at hnotadj
    obtain ⟨i, hne, hdist⟩ := hnotadj (hg_inj.ne huv)
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩⟩
    exact hdist hne
  let col : Fin N → Fin N → Fin d := fun u v =>
    if h : (badSet u v).Nonempty then (badSet u v).min' h else ⟨0, hd⟩
  refine ⟨col, fun u v => ?_, fun i ⟨f, hf⟩ => ?_⟩
  · dsimp only [col]
    simp only [hbad_symm u v]
  · refine no_oddCycle_hom_to_oddCycle hn (fun x => g (f x) i) fun u v huv => ?_
    obtain ⟨hfne, hcol⟩ := hf u v huv
    have hne : (badSet (f u) (f v)).Nonempty := hbad_ne (f u) (f v) hfne
    have hmem : col (f u) (f v) ∈ badSet (f u) (f v) := by
      dsimp only [col]
      simp only [hne, ↓reduceDIte]
      exact Finset.min'_mem _ hne
    rw [hcol] at hmem
    exact (Finset.mem_filter.mp hmem).2

end ZhuProof

/-- **Theorem 2.4** (`thm:zhu-main`), derived from Lemmas 4.2 and 4.3 (`hLink`, `hDown`). -/
theorem thm_zhu_main_of (hLink : stmt_lem_kary_link) (hDown : stmt_lem_kary_down) :
    stmt_thm_zhu_main := by
  refine ⟨fun n hn => ?_, ZhuProof.thm_zhu_part2, ZhuProof.thm_zhu_part3, ZhuProof.thm_zhu_part4⟩
  have hgood := ZhuProof.isGoodBox_const_redD hDown hn
  have hind := ZhuProof.indepNum_oddCycleComp_ge hLink hDown hn
  have hd : 1 ≤ redD n := ZhuProof.gRec_pos n 1
  have hcap : (((2 : ℝ) ^ redD n + 1) ^ ((1 : ℝ) / (redD n : ℝ))) ≤
      shannonCap (oddCycleComp n) := by
    have h := ZhuProof.shannonCap_oddCycleComp_ge hd hind
    simpa [Nat.cast_add, Nat.cast_pow] using h
  refine ⟨hgood, hind, hcap, fun hn2 => ?_⟩
  exact ZhuProof.hasOddCycleFreeColoring_of_indepNum hd hn2 (Nat.le_add_left 1 _) hind

end GoodBox
