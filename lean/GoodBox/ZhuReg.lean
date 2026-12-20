import GoodBox.ZhuRec

/-!
# Shifting-register base-`B` evaluator and sound sweep / Abel-summation checkers

Encodes active leaf multiplicities `A(a + j)` and `B(a + j)` as base-`B` polynomials in single
natural numbers `sA, sB`, stepping forward with strict 3-level loops (`strictNat`) so all kernel
reductions stay within default recursion and exponentiation limits by reflexivity.
-/

namespace GoodBox

namespace ZhuCertProof

open ZhuProof

/-! ### Base-`B` polynomial evaluation `polyEval` -/

def polyEval (B lo hi : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ l ∈ Finset.Icc lo hi, f l * B ^ (l - lo)

lemma polyEval_step {B lo hi : ℕ} (hle : lo ≤ hi) (f : ℕ → ℕ) :
    polyEval B lo hi f = f lo + B * polyEval B (lo + 1) hi f := by
  unfold polyEval
  have hIcc : Finset.Icc lo hi = insert lo (Finset.Icc (lo + 1) hi) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : lo ∉ Finset.Icc (lo + 1) hi := by simp
  rw [hIcc, Finset.sum_insert hnot, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' := (Finset.mem_Icc.mp hl).1
  have hexp : l - lo = (l - (lo + 1)) + 1 := by omega
  rw [hexp, pow_succ]
  ring

lemma polyEval_mod {B lo hi : ℕ} (hle : lo ≤ hi) (f : ℕ → ℕ) (hlt : f lo < B) :
    polyEval B lo hi f % B = f lo := by
  rw [polyEval_step hle, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

lemma polyEval_div {B lo hi : ℕ} (hle : lo ≤ hi) (f : ℕ → ℕ) (hlt : f lo < B) :
    polyEval B lo hi f / B = polyEval B (lo + 1) hi f := by
  have hB : 0 < B := by omega
  rw [polyEval_step hle, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hlt, zero_add]

lemma polyEval_add_point {B lo hi k v : ℕ} (hlo : lo ≤ k) (hhi : k ≤ hi) (f : ℕ → ℕ) :
    polyEval B lo hi (fun l => f l + if l = k then v else 0) =
      polyEval B lo hi f + v * B ^ (k - lo) := by
  unfold polyEval
  have hcongr : (∑ l ∈ Finset.Icc lo hi, (f l + if l = k then v else 0) * B ^ (l - lo)) =
      ∑ l ∈ Finset.Icc lo hi, (f l * B ^ (l - lo) + (if l = k then v * B ^ (l - lo) else 0)) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> ring
  rw [hcongr, Finset.sum_add_distrib, Finset.sum_ite_eq']
  have hk : k ∈ Finset.Icc lo hi := Finset.mem_Icc.mpr ⟨hlo, hhi⟩
  simp [hk]

lemma sum_Icc_add_point {lo hi k v : ℕ} (hlo : lo ≤ k) (hhi : k ≤ hi) (f g : ℕ → ℕ) :
    (∑ l ∈ Finset.Icc lo hi, (f l + if l = k then v else 0) * g l) =
      (∑ l ∈ Finset.Icc lo hi, f l * g l) + v * g k := by
  have hcongr : (∑ l ∈ Finset.Icc lo hi, (f l + if l = k then v else 0) * g l) =
      ∑ l ∈ Finset.Icc lo hi, (f l * g l + (if l = k then v * g l else 0)) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> ring
  rw [hcongr, Finset.sum_add_distrib, Finset.sum_ite_eq']
  have hk : k ∈ Finset.Icc lo hi := Finset.mem_Icc.mpr ⟨hlo, hhi⟩
  simp [hk]

lemma sum_Icc_step {lo hi : ℕ} (hle : lo ≤ hi) (f : ℕ → ℕ) :
    ∑ l ∈ Finset.Icc lo hi, f l = f lo + ∑ l ∈ Finset.Icc (lo + 1) hi, f l := by
  have hIcc : Finset.Icc lo hi = insert lo (Finset.Icc (lo + 1) hi) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : lo ∉ Finset.Icc (lo + 1) hi := by simp
  rw [hIcc, Finset.sum_insert hnot]

lemma sum_Icc_single {lo hi a : ℕ} (ha : a ∈ Finset.Icc lo hi) (g : ℕ → ℕ) :
    ∑ l ∈ Finset.Icc lo hi, (if l = a then 1 else 0) * g l = g a := by
  have hcongr : (∑ l ∈ Finset.Icc lo hi, (if l = a then 1 else 0) * g l) =
      ∑ l ∈ Finset.Icc lo hi, if l = a then g l else 0 :=
    Finset.sum_congr rfl fun l _ => by split_ifs <;> simp
  rw [hcongr, Finset.sum_ite_eq']; simp [ha]

/-! ### Strict evaluation helpers and 3-level loops -/

def strictNat {α : Type*} (n : ℕ) (k : ℕ → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

lemma strictNat_eq {α : Type*} (n : ℕ) (k : ℕ → α) : strictNat n k = k n := by
  cases n <;> rfl

structure RegState where
  a : ℕ
  pa : ℕ
  p3 : ℕ
  sA : ℕ
  sB : ℕ
  totA : ℕ
  totB : ℕ
  ok : Bool

def strictReg (r : RegState) (k : RegState → RegState) : RegState :=
  strictNat r.a fun a => strictNat r.pa fun pa => strictNat r.p3 fun p3 =>
  strictNat r.sA fun sA => strictNat r.sB fun sB => strictNat r.totA fun totA =>
  strictNat r.totB fun totB =>
    match r.ok with
    | true => k ⟨a, pa, p3, sA, sB, totA, totB, true⟩
    | false => k ⟨a, pa, p3, sA, sB, totA, totB, false⟩

lemma strictReg_eq (r : RegState) (k : RegState → RegState) : strictReg r k = k r := by
  rcases r with ⟨a, pa, p3, sA, sB, totA, totB, ok⟩
  cases ok <;> simp [strictReg, strictNat_eq]

def runR1 (f : RegState → RegState) : ℕ → RegState → RegState
  | 0, st => st
  | k + 1, st => strictReg (f st) (runR1 f k)

def runR2 (f : RegState → RegState) (m : ℕ) : ℕ → RegState → RegState
  | 0, st => st
  | k + 1, st => strictReg (runR1 f m st) (runR2 f m k)

def runR3 (f : RegState → RegState) (p q : ℕ) : ℕ → RegState → RegState
  | 0, st => st
  | k + 1, st => strictReg (runR2 f p q st) (runR3 f p q k)

lemma runR1_eq (f : RegState → RegState) : ∀ k st, runR1 f k st = f^[k] st := by
  intro k
  induction k with
  | zero => intro st; rfl
  | succ k ih =>
    intro st
    simp only [runR1, strictReg_eq, ih, Function.iterate_succ_apply]

lemma runR2_eq (f : RegState → RegState) (m : ℕ) :
    ∀ k st, runR2 f m k st = f^[m * k] st := by
  intro k
  induction k with
  | zero => intro st; simp [runR2]
  | succ k ih =>
    intro st
    simp only [runR2, strictReg_eq, runR1_eq, ih, ← Function.iterate_add_apply, Nat.mul_succ]

lemma runR3_eq (f : RegState → RegState) (p q : ℕ) :
    ∀ k st, runR3 f p q k st = f^[p * q * k] st := by
  intro k
  induction k with
  | zero => intro st; simp [runR3]
  | succ k ih =>
    intro st
    simp only [runR3, strictReg_eq, runR2_eq, ih, ← Function.iterate_add_apply, Nat.mul_succ]

structure PrefState where
  sA : ℕ
  sB : ℕ
  sa : ℕ
  sb : ℕ
  ok : Bool

def strictPref (r : PrefState) (k : PrefState → PrefState) : PrefState :=
  strictNat r.sA fun sA => strictNat r.sB fun sB => strictNat r.sa fun sa =>
  strictNat r.sb fun sb =>
    match r.ok with
    | true => k ⟨sA, sB, sa, sb, true⟩
    | false => k ⟨sA, sB, sa, sb, false⟩

lemma strictPref_eq (r : PrefState) (k : PrefState → PrefState) : strictPref r k = k r := by
  rcases r with ⟨sA, sB, sa, sb, ok⟩
  cases ok <;> simp [strictPref, strictNat_eq]

def runP1 (f : PrefState → PrefState) : ℕ → PrefState → PrefState
  | 0, st => st
  | k + 1, st => strictPref (f st) (runP1 f k)

def runP2 (f : PrefState → PrefState) (m : ℕ) : ℕ → PrefState → PrefState
  | 0, st => st
  | k + 1, st => strictPref (runP1 f m st) (runP2 f m k)

def runP3 (f : PrefState → PrefState) (p q : ℕ) : ℕ → PrefState → PrefState
  | 0, st => st
  | k + 1, st => strictPref (runP2 f p q st) (runP3 f p q k)

lemma runP1_eq (f : PrefState → PrefState) : ∀ k st, runP1 f k st = f^[k] st := by
  intro k
  induction k with
  | zero => intro st; rfl
  | succ k ih =>
    intro st
    simp only [runP1, strictPref_eq, ih, Function.iterate_succ_apply]

lemma runP2_eq (f : PrefState → PrefState) (m : ℕ) :
    ∀ k st, runP2 f m k st = f^[m * k] st := by
  intro k
  induction k with
  | zero => intro st; simp [runP2]
  | succ k ih =>
    intro st
    simp only [runP2, strictPref_eq, runP1_eq, ih, ← Function.iterate_add_apply, Nat.mul_succ]

lemma runP3_eq (f : PrefState → PrefState) (p q : ℕ) :
    ∀ k st, runP3 f p q k st = f^[p * q * k] st := by
  intro k
  induction k with
  | zero => intro st; simp [runP3]
  | succ k ih =>
    intro st
    simp only [runP3, strictPref_eq, runP2_eq, ih, ← Function.iterate_add_apply, Nat.mul_succ]

/-! ### Shifting-register forward step and soundness -/

def regStep (B B3 cut lo : ℕ) (chk : Bool) (st : RegState) : RegState :=
  let fit := Nat.ble st.totA (B - 1) && Nat.ble st.totB (B - 1)
  let sw := match chk && Nat.ble lo st.a with
    | true => Nat.ble (10 * st.totB + 1) (9 * st.totA)
    | false => true
  let ok' := st.ok && fit && sw
  let va := st.sA % B
  let sA' := st.sA / B + va + va * st.pa
  let vb := st.sB % B
  let rB := st.sB / B
  let pa' := st.pa * B
  match Nat.ble 2 st.a && Nat.ble st.a cut with
  | true =>
    let sB' := rB + vb * B + vb * pa' + vb * (st.pa * B3) + vb * st.p3
    ⟨st.a + 1, pa', st.p3 * B3, sA', sB', st.totA + va, st.totB + 3 * vb, ok'⟩
  | false =>
    let sB' := rB + vb + vb * st.pa
    let p3' := match Nat.ble st.a cut with | true => st.p3 * B3 | false => st.p3
    ⟨st.a + 1, pa', p3', sA', sB', st.totA + va, st.totB + vb, ok'⟩

def initReg (B : ℕ) : RegState := ⟨1, 1, B, 1, 1, 1, 1, true⟩

/-- Core invariant for iterating `regStep` `k` times from `initReg B`. -/
lemma regStep_invariant {B cut lo Kmax : ℕ} {chk : Bool}
    (hB : 2 ≤ B) (hK1 : 1 ≤ Kmax) (h4c : 4 * cut - 1 ≤ Kmax) (hlo : chk = true → 1 ≤ lo) :
    ∀ k : ℕ, 2 * k ≤ Kmax →
      let st := (regStep B (B * B * B) cut lo chk)^[k] (initReg B)
      st.a = k + 1 ∧ st.pa = B ^ k ∧ (k ≤ cut → st.p3 = B ^ (3 * k + 1)) ∧
      (st.ok = true →
        ∃ A Bf : ℕ → ℕ,
          st.sA = polyEval B (k + 1) Kmax A ∧
          st.sB = polyEval B (k + 1) Kmax Bf ∧
          st.totA = ∑ l ∈ Finset.Icc (k + 1) Kmax, A l ∧
          st.totB = ∑ l ∈ Finset.Icc (k + 1) Kmax, Bf l ∧
          (∀ n, k + 1 ≤ n → zhuR n = ∑ l ∈ Finset.Icc (k + 1) Kmax, A l * zhuF n l) ∧
          (∀ n, k + 1 ≤ n → gRec2 n 1 ≤ ∑ l ∈ Finset.Icc (k + 1) Kmax, Bf l * gRec2 n l) ∧
          (chk = true → ∀ n, lo ≤ n → n ≤ k → 10 * gRec2 n 1 < 9 * zhuR n)) := by
  intro k
  induction k with
  | zero =>
    intro _
    have h1 : (1 : ℕ) ∈ Finset.Icc 1 Kmax := Finset.mem_Icc.mpr ⟨le_rfl, hK1⟩
    refine ⟨rfl, by simp [initReg], fun _ => by simp [initReg], fun _ => ?_⟩
    refine ⟨fun l => if l = 1 then 1 else 0, fun l => if l = 1 then 1 else 0, ?_, ?_, ?_, ?_,
      fun n _ => ?_, fun n _ => ?_, fun hchk n hlon hn => by have := hlo hchk; omega⟩
    · unfold polyEval; rw [sum_Icc_single h1]; simp [initReg]
    · unfold polyEval; rw [sum_Icc_single h1]; simp [initReg]
    · rw [Finset.sum_ite_eq']; simp [initReg, h1]
    · rw [Finset.sum_ite_eq']; simp [initReg, h1]
    · rw [sum_Icc_single h1]; rfl
    · rw [sum_Icc_single h1]
  | succ k ih =>
    intro h2k
    obtain ⟨ha, hpa, hp3, hprev⟩ := ih (by omega)
    rw [Function.iterate_succ_apply']
    set st := (regStep B (B * B * B) cut lo chk)^[k] (initReg B)
    have hK_step : k + 1 ≤ Kmax := by omega
    have hpa_next : st.pa * B = B ^ (k + 1) := by rw [hpa, pow_succ]
    have hok_extract : ∀ (ok' : Bool),
        (match Nat.ble 2 st.a && Nat.ble st.a cut with
          | true => RegState.mk (st.a + 1) (st.pa * B) (st.p3 * (B * B * B))
              (st.sA / B + st.sA % B + st.sA % B * st.pa)
              (st.sB / B + st.sB % B * B + st.sB % B * (st.pa * B) +
                st.sB % B * (st.pa * (B * B * B)) + st.sB % B * st.p3)
              (st.totA + st.sA % B) (st.totB + 3 * (st.sB % B)) ok'
          | false => RegState.mk (st.a + 1) (st.pa * B)
              (match Nat.ble st.a cut with | true => st.p3 * (B * B * B) | false => st.p3)
              (st.sA / B + st.sA % B + st.sA % B * st.pa)
              (st.sB / B + st.sB % B + st.sB % B * st.pa)
              (st.totA + st.sA % B) (st.totB + st.sB % B) ok').ok = ok' := by
      intro ok'; cases (Nat.ble 2 st.a && Nat.ble st.a cut) <;> rfl
    refine ⟨?_, ?_, ?_, fun hok => ?_⟩
    · dsimp only [regStep]; cases (Nat.ble 2 st.a && Nat.ble st.a cut) <;> simp [ha]
    · dsimp only [regStep]; cases (Nat.ble 2 st.a && Nat.ble st.a cut) <;> exact hpa_next
    · intro hkcut
      have hble : Nat.ble st.a cut = true := Nat.ble_eq.mpr (by omega)
      have hp3_cur : st.p3 = B ^ (3 * k + 1) := hp3 (by omega)
      have hpow : B ^ (3 * k + 1) * (B * B * B) = B ^ (3 * (k + 1) + 1) := by
        rw [show 3 * (k + 1) + 1 = (3 * k + 1) + 3 by omega, pow_add]; ring
      dsimp only [regStep]
      cases (Nat.ble 2 st.a && Nat.ble st.a cut) <;> simp [hble, hp3_cur, hpow]
    · dsimp only [regStep] at hok
      rw [hok_extract] at hok
      have h1 := Bool.and_eq_true_iff.mp hok
      have h2 := Bool.and_eq_true_iff.mp h1.1
      have hfit := Bool.and_eq_true_iff.mp h2.2
      have htotA_lt : st.totA < B := by have := Nat.le_of_ble_eq_true hfit.1; omega
      have htotB_lt : st.totB < B := by have := Nat.le_of_ble_eq_true hfit.2; omega
      obtain ⟨A, Bf, hsA, hsB, htotA, htotB, hsumA, hsumB, hsw_prev⟩ := hprev h2.1
      have hA_lt : A (k + 1) < B := by
        have hle := Finset.single_le_sum (f := A) (fun _ _ => Nat.zero_le _)
          (Finset.mem_Icc.mpr ⟨le_rfl, hK_step⟩)
        omega
      have hB_lt : Bf (k + 1) < B := by
        have hle := Finset.single_le_sum (f := Bf) (fun _ _ => Nat.zero_le _)
          (Finset.mem_Icc.mpr ⟨le_rfl, hK_step⟩)
        omega
      have hmodA : st.sA % B = A (k + 1) := by rw [hsA]; exact polyEval_mod hK_step A hA_lt
      have hdivA : st.sA / B = polyEval B (k + 2) Kmax A := by
        rw [hsA]; exact polyEval_div hK_step A hA_lt
      have hmodB : st.sB % B = Bf (k + 1) := by rw [hsB]; exact polyEval_mod hK_step Bf hB_lt
      have hdivB : st.sB / B = polyEval B (k + 2) Kmax Bf := by
        rw [hsB]; exact polyEval_div hK_step Bf hB_lt
      have hsw_now : chk = true → ∀ n, lo ≤ n → n ≤ k + 1 → 10 * gRec2 n 1 < 9 * zhuR n := by
        intro hchk n hlo hn
        by_cases hnk : n ≤ k
        · exact hsw_prev hchk n hlo hnk
        · have hneq : n = k + 1 := by omega
          subst hneq
          have hble : Nat.ble lo st.a = true := Nat.ble_eq.mpr (by omega)
          have hsw := h1.2
          rw [hchk, hble] at hsw
          have hineq : 10 * st.totB + 1 ≤ 9 * st.totA := Nat.le_of_ble_eq_true hsw
          have hR : zhuR (k + 1) = st.totA := by
            rw [hsumA (k + 1) le_rfl, htotA]
            refine Finset.sum_congr rfl fun l hl => ?_
            rw [zhuF_of_ge (Finset.mem_Icc.mp hl).1, mul_one]
          have hG : gRec2 (k + 1) 1 ≤ st.totB := by
            rw [htotB]
            refine le_trans (hsumB (k + 1) le_rfl) (le_of_eq ?_)
            refine Finset.sum_congr rfl fun l hl => ?_
            rw [gRec2_of_ge (Finset.mem_Icc.mp hl).1, mul_one]
          omega
      -- Updated `A'` (identical in both branches)
      let A' : ℕ → ℕ := fun l =>
        (A l + if l = k + 2 then A (k + 1) else 0) + if l = 2 * (k + 1) then A (k + 1) else 0
      have hA'_poly : st.sA / B + st.sA % B + st.sA % B * st.pa =
          polyEval B (k + 2) Kmax A' := by
        rw [polyEval_add_point (by omega : k + 2 ≤ 2 * (k + 1)) h2k,
          polyEval_add_point le_rfl (by omega : k + 2 ≤ Kmax), hdivA, hmodA, hpa]
        have h0 : k + 2 - (k + 2) = 0 := by omega
        have hk : 2 * (k + 1) - (k + 2) = k := by omega
        rw [h0, hk, pow_zero, mul_one]
      have hA'_tot : st.totA + st.sA % B = ∑ l ∈ Finset.Icc (k + 2) Kmax, A' l := by
        have hstep := sum_Icc_step hK_step A
        rw [show k + 1 + 1 = k + 2 by omega] at hstep
        have h1' := sum_Icc_add_point (lo := k + 2) (hi := Kmax) (k := k + 2) (v := A (k + 1))
          le_rfl (by omega) A (fun _ => 1)
        have h2' := sum_Icc_add_point (lo := k + 2) (hi := Kmax) (k := 2 * (k + 1))
          (v := A (k + 1)) (by omega) h2k (fun l => A l + if l = k + 2 then A (k + 1) else 0)
          (fun _ => 1)
        simp only [mul_one] at h1' h2'
        rw [h2', h1', htotA, hstep, hmodA]; omega
      have hA'_sum : ∀ n, k + 2 ≤ n → zhuR n = ∑ l ∈ Finset.Icc (k + 2) Kmax, A' l * zhuF n l := by
        intro n hn
        have hstep := sum_Icc_step hK_step (fun l => A l * zhuF n l)
        have h1' := sum_Icc_add_point (lo := k + 2) (hi := Kmax) (k := k + 2) (v := A (k + 1))
          le_rfl (by omega) A (zhuF n)
        have h2' := sum_Icc_add_point (lo := k + 2) (hi := Kmax) (k := 2 * (k + 1))
          (v := A (k + 1)) (by omega) h2k (fun l => A l + if l = k + 2 then A (k + 1) else 0)
          (zhuF n)
        rw [h2', h1', hsumA n (by omega), hstep, zhuF_of_lt (by omega : 1 ≤ k + 1) (by omega),
          Nat.mul_add]
        have heq : k + 1 + 1 = k + 2 := by omega
        rw [heq]; omega
      have hkk : k + 1 + 1 = k + 2 := by omega
      dsimp only [regStep]
      cases hpol : (Nat.ble 2 st.a && Nat.ble st.a cut)
      · -- `t = 1` branch for `B`
        dsimp only
        let Bf' : ℕ → ℕ := fun l =>
          (Bf l + if l = k + 2 then Bf (k + 1) else 0) + if l = 2 * (k + 1) then Bf (k + 1) else 0
        refine ⟨A', Bf', hA'_poly, ?_, hA'_tot, ?_, hA'_sum, ?_, hsw_now⟩
        · rw [hkk, polyEval_add_point (by omega : k + 2 ≤ 2 * (k + 1)) h2k,
            polyEval_add_point le_rfl (by omega : k + 2 ≤ Kmax), hdivB, hmodB, hpa]
          have h0 : k + 2 - (k + 2) = 0 := by omega
          have hk : 2 * (k + 1) - (k + 2) = k := by omega
          rw [h0, hk, pow_zero, mul_one]
        · have hstep := sum_Icc_step hK_step Bf
          rw [hkk] at hstep ⊢
          have h1' := sum_Icc_add_point (lo := k + 2) (hi := Kmax) (k := k + 2) (v := Bf (k + 1))
            le_rfl (by omega) Bf (fun _ => 1)
          have h2' := sum_Icc_add_point (lo := k + 2) (hi := Kmax) (k := 2 * (k + 1))
            (v := Bf (k + 1)) (by omega) h2k (fun l => Bf l + if l = k + 2 then Bf (k + 1) else 0)
            (fun _ => 1)
          simp only [mul_one] at h1' h2'
          rw [h2', h1', htotB, hstep, hmodB]; omega
        · intro n hn
          have hstep := sum_Icc_step hK_step (fun l => Bf l * gRec2 n l)
          rw [hkk] at hstep ⊢
          have h1' := sum_Icc_add_point (lo := k + 2) (hi := Kmax) (k := k + 2) (v := Bf (k + 1))
            le_rfl (by omega) Bf (gRec2 n)
          have h2' := sum_Icc_add_point (lo := k + 2) (hi := Kmax) (k := 2 * (k + 1))
            (v := Bf (k + 1)) (by omega) h2k (fun l => Bf l + if l = k + 2 then Bf (k + 1) else 0)
            (gRec2 n)
          have hg := gRec2_le_step1 (n := n) (a := k + 1) (by omega) (by omega)
          rw [hkk] at hg
          have hmul := Nat.mul_le_mul_left (Bf (k + 1)) hg
          rw [Nat.mul_add] at hmul
          have hprevB := hsumB n (by omega)
          rw [h2', h1']; omega
      · -- `t = 2` branch for `B`
        dsimp only
        have h2a : 2 ≤ k + 1 := by
          have := Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp hpol).1; omega
        have hacut : k + 1 ≤ cut := by
          have := Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp hpol).2; omega
        have hp3_cur : st.p3 = B ^ (3 * k + 1) := hp3 (by omega)
        let f1 : ℕ → ℕ := fun l => Bf l + if l = k + 3 then Bf (k + 1) else 0
        let f2 : ℕ → ℕ := fun l => f1 l + if l = 2 * k + 3 then Bf (k + 1) else 0
        let f3 : ℕ → ℕ := fun l => f2 l + if l = 2 * k + 5 then Bf (k + 1) else 0
        let Bf' : ℕ → ℕ := fun l => f3 l + if l = 4 * k + 3 then Bf (k + 1) else 0
        refine ⟨A', Bf', hA'_poly, ?_, hA'_tot, ?_, hA'_sum, ?_, hsw_now⟩
        · rw [hkk, polyEval_add_point (by omega : k + 2 ≤ 4 * k + 3) (by omega : 4 * k + 3 ≤ Kmax),
            polyEval_add_point (by omega : k + 2 ≤ 2 * k + 5) (by omega : 2 * k + 5 ≤ Kmax),
            polyEval_add_point (by omega : k + 2 ≤ 2 * k + 3) (by omega : 2 * k + 3 ≤ Kmax),
            polyEval_add_point (by omega : k + 2 ≤ k + 3) (by omega : k + 3 ≤ Kmax),
            hdivB, hmodB, hpa, hp3_cur]
          have e1 : k + 3 - (k + 2) = 1 := by omega
          have e2 : 2 * k + 3 - (k + 2) = k + 1 := by omega
          have e3 : 2 * k + 5 - (k + 2) = k + 3 := by omega
          have e4 : 4 * k + 3 - (k + 2) = 3 * k + 1 := by omega
          rw [e1, e2, e3, e4, pow_one, pow_succ, pow_add]
          ring
        · have hstep := sum_Icc_step hK_step Bf
          rw [hkk] at hstep ⊢
          have s1 := sum_Icc_add_point (lo := k + 2) (hi := Kmax) (k := k + 3) (v := Bf (k + 1))
            (by omega) (by omega) Bf (fun _ => 1)
          have s2 := sum_Icc_add_point (lo := k + 2) (hi := Kmax) (k := 2 * k + 3)
            (v := Bf (k + 1)) (by omega) (by omega) f1 (fun _ => 1)
          have s3 := sum_Icc_add_point (lo := k + 2) (hi := Kmax) (k := 2 * k + 5)
            (v := Bf (k + 1)) (by omega) (by omega) f2 (fun _ => 1)
          have s4 := sum_Icc_add_point (lo := k + 2) (hi := Kmax) (k := 4 * k + 3)
            (v := Bf (k + 1)) (by omega) (by omega) f3 (fun _ => 1)
          simp only [mul_one] at s1 s2 s3 s4
          rw [s4, s3, s2, s1, htotB, hstep, hmodB]; omega
        · intro n hn
          have hstep := sum_Icc_step hK_step (fun l => Bf l * gRec2 n l)
          have s1 := sum_Icc_add_point (lo := k + 2) (hi := Kmax) (k := k + 3) (v := Bf (k + 1))
            (by omega) (by omega) Bf (gRec2 n)
          have s2 := sum_Icc_add_point (lo := k + 2) (hi := Kmax) (k := 2 * k + 3)
            (v := Bf (k + 1)) (by omega) (by omega) f1 (gRec2 n)
          have s3 := sum_Icc_add_point (lo := k + 2) (hi := Kmax) (k := 2 * k + 5)
            (v := Bf (k + 1)) (by omega) (by omega) f2 (gRec2 n)
          have s4 := sum_Icc_add_point (lo := k + 2) (hi := Kmax) (k := 4 * k + 3)
            (v := Bf (k + 1)) (by omega) (by omega) f3 (gRec2 n)
          have hg := gRec2_le_step2 (n := n) (a := k + 1) (by omega) (by omega)
          have e1 : k + 1 + 2 = k + 3 := by omega
          have e2 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
          have e3 : 2 * (k + 1) + 3 = 2 * k + 5 := by omega
          have e4 : 4 * (k + 1) - 1 = 4 * k + 3 := by omega
          rw [e1, e2, e3, e4] at hg
          have hmul := Nat.mul_le_mul_left (Bf (k + 1)) hg
          simp only [Nat.mul_add] at hmul
          have hprevB := hsumB n (by omega)
          have hkk : k + 1 + 1 = k + 2 := by omega
          rw [hkk] at hstep ⊢
          rw [s4, s3, s2, s1]; omega

/-! ### Prefix checker and Abel-summation soundness -/

def prefStep (B num den : ℕ) (st : PrefState) : PrefState :=
  let sa' := st.sa + st.sA % B
  let sb' := st.sb + st.sB % B
  ⟨st.sA / B, st.sB / B, sa', sb', st.ok && Nat.ble (den * sb') (num * sa')⟩

lemma prefStep_invariant {B M Kmax num den : ℕ} {A Bf : ℕ → ℕ}
    (hA_lt : ∀ l ∈ Finset.Icc M Kmax, A l < B)
    (hB_lt : ∀ l ∈ Finset.Icc M Kmax, Bf l < B) :
    ∀ m : ℕ, M + m ≤ Kmax + 1 →
      let st := (prefStep B num den)^[m] ⟨polyEval B M Kmax A, polyEval B M Kmax Bf, 0, 0, true⟩
      st.sA = polyEval B (M + m) Kmax A ∧
      st.sB = polyEval B (M + m) Kmax Bf ∧
      st.sa = ∑ l ∈ Finset.Ico M (M + m), A l ∧
      st.sb = ∑ l ∈ Finset.Ico M (M + m), Bf l ∧
      (st.ok = true → ∀ K, M ≤ K → K < M + m →
        den * (∑ l ∈ Finset.Icc M K, Bf l) ≤ num * (∑ l ∈ Finset.Icc M K, A l)) := by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨by simp, by simp, by simp, by simp, fun _ K h1 h2 => by omega⟩
  | succ m ih =>
    intro hm
    obtain ⟨hsA, hsB, hsa, hsb, hok_prev⟩ := ih (by omega)
    rw [Function.iterate_succ_apply']
    set st := (prefStep B num den)^[m] ⟨polyEval B M Kmax A, polyEval B M Kmax Bf, 0, 0, true⟩
    have hle : M + m ≤ Kmax := by omega
    have hmem : M + m ∈ Finset.Icc M Kmax := Finset.mem_Icc.mpr ⟨by omega, hle⟩
    have hmodA : st.sA % B = A (M + m) := by rw [hsA]; exact polyEval_mod hle A (hA_lt _ hmem)
    have hdivA : st.sA / B = polyEval B (M + (m + 1)) Kmax A := by
      rw [hsA, show M + (m + 1) = M + m + 1 by omega]; exact polyEval_div hle A (hA_lt _ hmem)
    have hmodB : st.sB % B = Bf (M + m) := by rw [hsB]; exact polyEval_mod hle Bf (hB_lt _ hmem)
    have hdivB : st.sB / B = polyEval B (M + (m + 1)) Kmax Bf := by
      rw [hsB, show M + (m + 1) = M + m + 1 by omega]; exact polyEval_div hle Bf (hB_lt _ hmem)
    have hIco : Finset.Ico M (M + (m + 1)) = insert (M + m) (Finset.Ico M (M + m)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : M + m ∉ Finset.Ico M (M + m) := by simp
    have hsa' : st.sa + st.sA % B = ∑ l ∈ Finset.Ico M (M + (m + 1)), A l := by
      rw [hIco, Finset.sum_insert hnot, hsa, hmodA]; omega
    have hsb' : st.sb + st.sB % B = ∑ l ∈ Finset.Ico M (M + (m + 1)), Bf l := by
      rw [hIco, Finset.sum_insert hnot, hsb, hmodB]; omega
    refine ⟨hdivA, hdivB, hsa', hsb', fun hok K hMK hKlt => ?_⟩
    dsimp only [prefStep] at hok
    have hpair := Bool.and_eq_true_iff.mp hok
    by_cases hlt : K < M + m
    · exact hok_prev hpair.1 K hMK hlt
    · have hKeq : K = M + m := by omega
      subst hKeq
      have hIcc_eq : Finset.Icc M (M + m) = Finset.Ico M (M + (m + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [hIcc_eq, ← hsa', ← hsb']
      exact Nat.le_of_ble_eq_true hpair.2

lemma abel_gRec2_bound {M Kmax : ℕ} {A Bf : ℕ → ℕ} {lam : ℝ} (hM : 2 ≤ M) (hMK : M ≤ Kmax)
    (hA : ∀ n, M ≤ n → zhuR n = ∑ l ∈ Finset.Icc M Kmax, A l * zhuF n l)
    (hB : ∀ n, M ≤ n → gRec2 n 1 ≤ ∑ l ∈ Finset.Icc M Kmax, Bf l * zhuF n l)
    (hcert : ∀ K ∈ Finset.Icc M Kmax,
      ((∑ l ∈ Finset.Icc M K, Bf l : ℕ) : ℝ) ≤ lam * ((∑ l ∈ Finset.Icc M K, A l : ℕ) : ℝ)) :
    ∀ n, M ≤ n → (gRec2 n 1 : ℝ) ≤ lam * (zhuR n : ℝ) := by
  intro n hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMK
  let c : ℕ → ℝ := fun l => lam * (A l : ℝ) - (Bf l : ℝ)
  let f : ℕ → ℝ := fun l => (zhuF n l : ℝ)
  have hprefix_nn : ∀ K ∈ Finset.Icc M (M + d), 0 ≤ ∑ l ∈ Finset.Icc M K, c l := by
    intro K hK
    have h1 := hcert K hK
    simp only [c, Finset.sum_sub_distrib, ← Finset.mul_sum, Nat.cast_sum] at h1 ⊢
    linarith
  have hab := abel_sum_Icc c f M d
  have hsum_nn : 0 ≤ ∑ l ∈ Finset.Icc M (M + d), c l * f l := by
    rw [hab]
    refine add_nonneg (mul_nonneg (hprefix_nn (M + d) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
      (Nat.cast_nonneg _)) ?_
    refine Finset.sum_nonneg fun K hK => ?_
    have hK' := Finset.mem_Ico.mp hK
    refine mul_nonneg (hprefix_nn K (Finset.mem_Icc.mpr ⟨hK'.1, by omega⟩)) ?_
    have hanti : zhuF n (K + 1) ≤ zhuF n K := zhuF_antitone_step (by omega)
    have hanti_r : (zhuF n (K + 1) : ℝ) ≤ (zhuF n K : ℝ) := by exact_mod_cast hanti
    dsimp only [f]; linarith
  have hA_r : (zhuR n : ℝ) = ∑ l ∈ Finset.Icc M (M + d), (A l : ℝ) * (zhuF n l : ℝ) := by
    have := hA n hn; exact_mod_cast this
  have hB_r : (gRec2 n 1 : ℝ) ≤ ∑ l ∈ Finset.Icc M (M + d), (Bf l : ℝ) * (zhuF n l : ℝ) := by
    have := hB n hn; exact_mod_cast this
  have hdiff_eq : ∑ l ∈ Finset.Icc M (M + d), c l * f l =
      lam * (zhuR n : ℝ) - ∑ l ∈ Finset.Icc M (M + d), (Bf l : ℝ) * (zhuF n l : ℝ) := by
    rw [hA_r, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => by dsimp only [c, f]; ring
  linarith

lemma abel_cert_sound {B M cut Kmax num den : ℕ}
    (hB : 2 ≤ B) (hM : 2 ≤ M) (hMK : M ≤ Kmax)
    (h2M : 2 * (M - 1) ≤ Kmax) (h4c : 4 * cut - 1 ≤ Kmax) (hden : 0 < den)
    (hbuild : ((regStep B (B * B * B) cut 0 false)^[M - 1] (initReg B)).ok = true)
    (hfitA : ((regStep B (B * B * B) cut 0 false)^[M - 1] (initReg B)).totA < B)
    (hfitB : ((regStep B (B * B * B) cut 0 false)^[M - 1] (initReg B)).totB < B)
    (hpref :
      ((prefStep B num den)^[Kmax - M + 1]
        ⟨((regStep B (B * B * B) cut 0 false)^[M - 1] (initReg B)).sA,
         ((regStep B (B * B * B) cut 0 false)^[M - 1] (initReg B)).sB, 0, 0, true⟩).ok = true) :
    ∀ n, M ≤ n → (gRec2 n 1 : ℝ) ≤ ((num : ℝ) / (den : ℝ)) * (zhuR n : ℝ) := by
  have hinv := regStep_invariant (B := B) (cut := cut) (lo := 0) (Kmax := Kmax) (chk := false)
    hB (by omega) h4c (fun h => Bool.noConfusion h) (M - 1) h2M
  obtain ⟨A, Bf, hsA, hsB, htotA, htotB, hsumA, hsumB, _⟩ := hinv.2.2.2 hbuild
  have hM1 : M - 1 + 1 = M := by omega
  rw [hM1] at hsA hsB htotA htotB hsumA hsumB
  have hA_lt : ∀ l ∈ Finset.Icc M Kmax, A l < B := fun l hl => by
    have hle := Finset.single_le_sum (f := A) (fun _ _ => Nat.zero_le _) hl
    omega
  have hB_lt : ∀ l ∈ Finset.Icc M Kmax, Bf l < B := fun l hl => by
    have hle := Finset.single_le_sum (f := Bf) (fun _ _ => Nat.zero_le _) hl
    omega
  rw [hsA, hsB] at hpref
  have hcert_nat := (prefStep_invariant hA_lt hB_lt (Kmax - M + 1) (by omega)).2.2.2.2 hpref
  refine abel_gRec2_bound (Bf := Bf) hM hMK hsumA (fun n hn => ?_) (fun K hK => ?_)
  · exact le_trans (hsumB n hn)
      (Finset.sum_le_sum fun l _ => Nat.mul_le_mul_left _ (gRec2_le_zhuF n l))
  · have hK' := Finset.mem_Icc.mp hK
    have hnat := hcert_nat K hK'.1 (by omega)
    have hreal : (den : ℝ) * ((∑ l ∈ Finset.Icc M K, Bf l : ℕ) : ℝ) ≤
        (num : ℝ) * ((∑ l ∈ Finset.Icc M K, A l : ℕ) : ℝ) := by exact_mod_cast hnat
    have hden_pos : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
    rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
    linarith

lemma sweep_cert_sound {B cut lo hi : ℕ}
    (hB : 2 ≤ B) (hlo : 1 ≤ lo) (hhi : 1 ≤ hi)
    (hok : ((regStep B (B * B * B) cut lo true)^[hi] (initReg B)).ok = true) :
    ∀ n, lo ≤ n → n ≤ hi → 10 * gRec2 n 1 < 9 * zhuR n := by
  set Kmax := max (2 * hi) (4 * cut)
  have hinv := regStep_invariant (B := B) (cut := cut) (lo := lo) (Kmax := Kmax) (chk := true)
    hB (by omega) (by omega) (fun _ => hlo) hi (by omega)
  obtain ⟨_, _, _, _, _, _, _, _, hsw⟩ := hinv.2.2.2 hok
  exact hsw rfl

end ZhuCertProof

end GoodBox
