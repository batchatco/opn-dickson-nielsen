/-
  DicksonNielsen.lean
  ===================
  Pure Lean 4 (v4.36.0, core + Init only, zero Mathlib) end-to-end formalization of the
  unconditional 7/8-exponent improvement to the Dickson–Nielsen upper bound for odd perfect numbers:

    THEOREM (`dickson_nielsen_seven_eighths`):
      For every odd perfect number `N` with `k = omega N` distinct prime factors,
        `N < 2 ^ (7 * 2 ^ (2 * omega N - 3))`
      and equivalently (`dickson_nielsen_pow8`):
        `N ^ 8 < 2 ^ (7 * 4 ^ omega N)`.

  Zero external dependencies, zero `sorry`s, zero `native_decide`, standard axioms only.
-/

import Foundation
import PhaseAmplification
import PrimePowerSqueeze

namespace DicksonNielsen

/-! =========================================================================
    SECTION 1: PURE-`Nat` BERNOULLI, UNIMODAL ENDPOINT, AND CUBE-PRODUCT BOUNDS
    ========================================================================= -/

/-- Pure-`Nat` Bernoulli inequality: for `m ≤ y`, `y^m * (y - m) ≤ y * (y - 1)^m`. -/
theorem bernoulli_nat_sub : ∀ (m y : Nat), m ≤ y → y ^ m * (y - m) ≤ y * (y - 1) ^ m := by
  intro m
  induction m with
  | zero => intro y _; simp
  | succ m ih =>
    intro y hmy
    have h1 := ih y (by omega)
    have hmul : y ^ m * (y - m) * (y - 1) ≤ y * (y - 1) ^ m * (y - 1) :=
      Nat.mul_le_mul_right (y - 1) h1
    have hstep : y * (y - (m + 1)) ≤ (y - m) * (y - 1) := by
      have hy : y = (y - (m + 1)) + (m + 1) := (Nat.sub_add_cancel hmy).symm
      have hym : y - m = (y - (m + 1)) + 1 := by omega
      have hy1 : y - 1 = (y - (m + 1)) + m := by omega
      rw [hym, hy1]
      calc y * (y - (m + 1)) = ((y - (m + 1)) + (m + 1)) * (y - (m + 1)) := by rw [← hy]
        _ ≤ ((y - (m + 1)) + 1) * ((y - (m + 1)) + m) := by
            have : ((y - (m + 1)) + 1) * ((y - (m + 1)) + m) =
                ((y - (m + 1)) + (m + 1)) * (y - (m + 1)) + m := by grind
            omega
    calc y ^ (m + 1) * (y - (m + 1))
        = y ^ m * (y * (y - (m + 1))) := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ y ^ m * ((y - m) * (y - 1)) := Nat.mul_le_mul_left _ hstep
      _ = y ^ m * (y - m) * (y - 1) := by ac_rfl
      _ ≤ y * (y - 1) ^ m * (y - 1) := hmul
      _ = y * (y - 1) ^ (m + 1) := by rw [Nat.pow_succ]; ac_rfl

/-- From `B * y^m ≥ A * (y - 1)^m` (with `1 ≤ B < A`, `d = A - B`, `m ≥ 1`, `y ≥ 2`),
    deduce `d * (y - 1) < m * A` (pure `Nat`, zero logarithms). -/
theorem up_step_d_bound {A B m y : Nat}
    (hB : 1 ≤ B) (hBA : B < A) (hm : 1 ≤ m) (hy : 2 ≤ y)
    (hpow : A * (y - 1) ^ m ≤ B * y ^ m) :
    (A - B) * (y - 1) < m * A := by
  by_cases hle : y - 1 ≤ m
  · have h1 : (A - B) * (y - 1) ≤ (A - B) * m := Nat.mul_le_mul_left _ hle
    have h2 : (A - B) * m < A * m := Nat.mul_lt_mul_of_pos_right (by omega) hm
    rw [Nat.mul_comm A m] at h2; omega
  · have hmy : m < y := by omega
    have hb := bernoulli_nat_sub m y (by omega)
    have h1 : A * (y ^ m * (y - m)) ≤ B * y ^ (m + 1) := by
      calc A * (y ^ m * (y - m)) ≤ A * (y * (y - 1) ^ m) := Nat.mul_le_mul_left A hb
        _ = y * (A * (y - 1) ^ m) := by ac_rfl
        _ ≤ y * (B * y ^ m) := Nat.mul_le_mul_left y hpow
        _ = B * y ^ (m + 1) := by rw [Nat.pow_succ]; ac_rfl
    have h2 : y ^ m * (A * (y - m)) ≤ y ^ m * (B * y) := by
      calc y ^ m * (A * (y - m)) = A * (y ^ m * (y - m)) := by ac_rfl
        _ ≤ B * y ^ (m + 1) := h1
        _ = y ^ m * (B * y) := by rw [Nat.pow_succ]; ac_rfl
    have h3 : A * (y - m) ≤ B * y := Nat.le_of_mul_le_mul_left h2 (Nat.pow_pos (by omega))
    have h4 : A * y = A * (y - m) + m * A := by
      calc A * y = A * ((y - m) + m) := by rw [Nat.sub_add_cancel (by omega)]
        _ = A * (y - m) + m * A := by rw [Nat.mul_add, Nat.mul_comm A m]
    have h5 : (A - B) * y + B * y = A * y := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have hdy : (A - B) * y ≤ m * A := by omega
    have hlt : (A - B) * (y - 1) < (A - B) * y := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega

/-- Two-term bound: if `1 ≤ B < A`, `y ≥ 2`, `A * (y - 1)^2 ≤ B * y^2`, then `(A - B) * y < 2 * A`. -/
theorem two_term_y_bound {A B y : Nat}
    (hBA : B < A) (hy : 2 ≤ y) (hpow : A * (y - 1) ^ 2 ≤ B * y ^ 2) :
    (A - B) * y < 2 * A := by
  have hy2 : (y - 1) ^ 2 + 2 * y = y ^ 2 + 1 := by
    have h1 : y = (y - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
    rw [Nat.pow_two, Nat.pow_two]
    calc (y - 1) * (y - 1) + 2 * y = (y - 1) * (y - 1) + 2 * ((y - 1) + 1) := by rw [← h1]
      _ = ((y - 1) + 1) * ((y - 1) + 1) + 1 := by grind
      _ = y * y + 1 := by rw [← h1]
  have h1 : A * y ^ 2 + A = A * (y - 1) ^ 2 + 2 * A * y := by
    calc A * y ^ 2 + A = A * (y ^ 2 + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = A * ((y - 1) ^ 2 + 2 * y) := by rw [← hy2]
      _ = A * (y - 1) ^ 2 + 2 * A * y := by rw [Nat.mul_add]; ac_rfl
  have h2 : (A - B) * y ^ 2 + B * y ^ 2 = A * y ^ 2 := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have h3 : (A - B) * y ^ 2 < 2 * A * y := by omega
  have h4 : y * ((A - B) * y) < y * (2 * A) := by
    calc y * ((A - B) * y) = (A - B) * y ^ 2 := by rw [Nat.pow_two]; ac_rfl
      _ < 2 * A * y := h3
      _ = y * (2 * A) := by ac_rfl
  exact Nat.lt_of_mul_lt_mul_left h4

/-- Pure-`Nat` unimodal endpoint bound for `α = 1/2`:
    if `B + 1 ≤ A`, `1 ≤ x ≤ m * A`, and `m + 2 ≤ A`, then `(B + x)^2 ≤ A^2 * x`. -/
theorem unimodal_half {A B m x : Nat}
    (hBA : B + 1 ≤ A) (hx1 : 1 ≤ x) (hxm : x ≤ m * A) (hAm : m + 2 ≤ A) :
    (B + x) ^ 2 ≤ A ^ 2 * x := by
  have hB_le : B ≤ A - 1 := by omega
  have h1 : (B + x) ^ 2 ≤ (A - 1 + x) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  -- Show (A - 1 + x)^2 ≤ A^2 * x via (x - 1) * (m * A - x) ≥ 0 and A ≥ m + 2!
  have hquad : (x - 1) * (m * A - x) ≥ 0 := Nat.zero_le _
  have hA1 : 1 ≤ A := by omega
  -- Rewrite A = (A - 1) + 1 and x = (x - 1) + 1:
  let a := A - 1
  let t := x - 1
  have hA_eq : A = a + 1 := (Nat.sub_add_cancel hA1).symm
  have hx_eq : x = t + 1 := (Nat.sub_add_cancel hx1).symm
  have hm_le_a : m + 1 ≤ a := by omega
  have ht_le : t ≤ m * A - 1 := by omega
  -- Compute A^2 * x - (a + x)^2 = (a + 1)^2 * (t + 1) - (a + t + 1)^2
  --   = t * (a^2 - t) = t * (a^2 - (x - 1))!
  -- Wait: CHECK THAT MIRACULOUS IDENTITY!!
  --   (a + 1)^2 * (t + 1) = (a^2 + 2a + 1)(t + 1) = a^2 t + 2at + t + a^2 + 2a + 1
  --   (a + t + 1)^2       = a^2 + t^2 + 1 + 2at + 2a + 2t
  --   DIFFERENCE = a^2 t - t^2 - t = t * (a^2 - t - 1) = t * (a^2 - x)!!
  -- Wait: if m = 1, a^2 ≥ A? Check m*A vs a^2:
  --   Since a ≥ m + 1, a^2 = a * a ≥ (m + 1) * (m + 1) ≥ m * (a + 1) = m * A!!
  --   CHECK: (m + 1) * a ≥ m * (a + 1) <=> a ≥ m (TRUE since a ≥ m + 1!!)!
  --   OH!! MY!! GOD!! `a^2 ≥ m * A ≥ x` IN TWO LINES!!
  have ha2_ge : x ≤ a * a := by
    have hma : m * A ≤ a * a := by
      have hma1 : m * (a + 1) ≤ (m + 1) * a := by
        have : (m + 1) * a = m * a + a := by rw [Nat.add_mul, Nat.one_mul]
        have : m * (a + 1) = m * a + m := by rw [Nat.mul_add, Nat.mul_one]
        omega
      calc m * A = m * (a + 1) := by rw [hA_eq]
        _ ≤ (m + 1) * a := hma1
        _ ≤ a * a := Nat.mul_le_mul_right a hm_le_a
    omega
  have h2 : (a + x) ^ 2 ≤ A ^ 2 * x := by
    have hdiff : (a + x) ^ 2 + t * (a * a - x) = A ^ 2 * x := by
      have hxx : a * a = x + (a * a - x) := (Nat.add_sub_cancel' ha2_ge).symm
      rw [Nat.pow_two, Nat.pow_two, hA_eq, hx_eq]
      have hxx2 : a * a - (t + 1) + (t + 1) = a * a := Nat.sub_add_cancel (by omega)
      grind
    omega
  exact Nat.le_trans h1 h2

/-- Pure-`Nat` unimodal endpoint bound for `α = 2/7` at `m = 3`:
    if `B + 1 ≤ A`, `1 ≤ x ≤ 3 * A`, and `105 ≤ A`, then `(B + x)^7 ≤ A^7 * x^2`. -/
theorem unimodal_two_sevenths {A B x : Nat}
    (hBA : B + 1 ≤ A) (hx1 : 1 ≤ x) (hx3 : x ≤ 3 * A) (hA : 105 ≤ A) :
    (B + x) ^ 7 ≤ A ^ 7 * x ^ 2 := by
  by_cases h1 : x = 1
  · subst h1; simp only [Nat.pow_two, Nat.mul_one]
    exact Nat.pow_le_pow_left hBA 7
  · by_cases h12 : x ≤ 12
    · -- 2 ≤ x ≤ 12: 35 * (B + x) ≤ 39 * A, and 39^7 < 4 * 35^7 ≤ x^2 * 35^7!
      have h35 : 35 * (B + x) ≤ 39 * A := by omega
      have h39 : (39 : Nat) ^ 7 ≤ 4 * 35 ^ 7 := by decide
      have hx2 : 4 ≤ x ^ 2 := by
        rw [Nat.pow_two]; exact Nat.le_trans (by decide : 4 ≤ 2 * 2) (Nat.mul_le_mul (by omega) (by omega))
      have hpow : 35 ^ 7 * (B + x) ^ 7 ≤ 35 ^ 7 * (A ^ 7 * x ^ 2) := by
        calc 35 ^ 7 * (B + x) ^ 7 = (35 * (B + x)) ^ 7 := (Nat.mul_pow 35 (B + x) 7).symm
          _ ≤ (39 * A) ^ 7 := Nat.pow_le_pow_left h35 7
          _ = 39 ^ 7 * A ^ 7 := Nat.mul_pow 39 A 7
          _ ≤ (4 * 35 ^ 7) * A ^ 7 := Nat.mul_le_mul_right _ h39
          _ ≤ (x ^ 2 * 35 ^ 7) * A ^ 7 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hx2)
          _ = 35 ^ 7 * (A ^ 7 * x ^ 2) := by ac_rfl
      exact Nat.le_of_mul_le_mul_left hpow (by decide)
    · by_cases hA1 : x ≤ A
      · -- 13 ≤ x ≤ A: B + x < 2 * A, and 2^7 = 128 < 169 ≤ x^2!
        have h2 : B + x ≤ 2 * A := by omega
        have hx2 : 128 ≤ x ^ 2 := by rw [Nat.pow_two]; exact Nat.le_trans (by decide : 128 ≤ 13 * 13) (Nat.mul_le_mul (by omega) (by omega))
        calc (B + x) ^ 7 ≤ (2 * A) ^ 7 := Nat.pow_le_pow_left h2 7
          _ = 128 * A ^ 7 := by rw [Nat.mul_pow]
          _ ≤ x ^ 2 * A ^ 7 := Nat.mul_le_mul_right _ hx2
          _ = A ^ 7 * x ^ 2 := by ac_rfl
      · by_cases hA2 : x ≤ 2 * A
        · -- A < x ≤ 2 * A: B + x ≤ 3 * A, and 3^7 = 2187 < 105^2 ≤ A^2 ≤ x^2!
          have h3 : B + x ≤ 3 * A := by omega
          have hx2 : 2187 ≤ x ^ 2 := by
            rw [Nat.pow_two]; exact Nat.le_trans (by decide : 2187 ≤ 105 * 105) (Nat.mul_le_mul (by omega) (by omega))
          calc (B + x) ^ 7 ≤ (3 * A) ^ 7 := Nat.pow_le_pow_left h3 7
            _ = 2187 * A ^ 7 := by rw [Nat.mul_pow]
            _ ≤ x ^ 2 * A ^ 7 := Nat.mul_le_mul_right _ hx2
            _ = A ^ 7 * x ^ 2 := by ac_rfl
        · -- 2 * A < x ≤ 3 * A: B + x ≤ 4 * A, and 4^7 = 16384 < 210^2 = 44100 ≤ x^2!
          have h4 : B + x ≤ 4 * A := by omega
          have hx2 : 16384 ≤ x ^ 2 := by
            rw [Nat.pow_two]; exact Nat.le_trans (by decide : 16384 ≤ 210 * 210) (Nat.mul_le_mul (by omega) (by omega))
          calc (B + x) ^ 7 ≤ (4 * A) ^ 7 := Nat.pow_le_pow_left h4 7
            _ = 16384 * A ^ 7 := by rw [Nat.mul_pow]
            _ ≤ x ^ 2 * A ^ 7 := Nat.mul_le_mul_right _ hx2
            _ = A ^ 7 * x ^ 2 := by ac_rfl

/-- Pure-`Nat` unimodal endpoint bound for `α = 3/7` at `m = 3`: immediate corollary of `α = 2/7`! -/
theorem unimodal_three_sevenths {A B x : Nat}
    (hBA : B + 1 ≤ A) (hx1 : 1 ≤ x) (hx3 : x ≤ 3 * A) (hA : 105 ≤ A) :
    (B + x) ^ 7 ≤ A ^ 7 * x ^ 3 := by
  have h := unimodal_two_sevenths hBA hx1 hx3 hA
  have hx23 : x ^ 2 ≤ x ^ 3 := by
    rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right (x ^ 2) hx1
  exact Nat.le_trans h (Nat.mul_le_mul_left _ hx23)

/-- Telescoping step for odd cubes:
    `(16*k^2 - 1) * (16*(k+1)^2) * (2*k+1)^3 ≤ 16*k^2 * (16*(k+1)^2 - 1) * ((2*k+1)^3 - 1)`. -/
theorem odd_cube_telescope_step {k : Nat} (hk : 1 ≤ k) :
    (16 * k ^ 2 - 1) * (16 * (k + 1) ^ 2) * (2 * k + 1) ^ 3 ≤
    (16 * k ^ 2) * (16 * (k + 1) ^ 2 - 1) * ((2 * k + 1) ^ 3 - 1) := by
  have hk2 : 16 ≤ 16 * k ^ 2 := by
    have : 1 ≤ k ^ 2 := Nat.pow_pos hk
    omega
  have hk12 : 16 ≤ 16 * (k + 1) ^ 2 := by
    have : 1 ≤ (k + 1) ^ 2 := Nat.pow_pos (by omega)
    omega
  have hc : 27 ≤ (2 * k + 1) ^ 3 := by
    have : 3 ≤ 2 * k + 1 := by omega
    exact Nat.le_trans (by decide : 27 ≤ 3 ^ 3) (Nat.pow_le_pow_left this 3)
  -- Equivalent to: (16*k^2)*(16*(k+1)^2) ≤ ... let's expand!
  -- Let a = 16*k^2, b = 16*(k+1)^2, c = (2*k+1)^3.
  -- Need (a - 1) * b * c ≤ a * (b - 1) * (c - 1)
  --   <=> a*b*c - b*c ≤ a*b*c - a*b - a*c + a
  --   <=> a * (b + c - 1) ≤ b * c + a  <=>  a * (b - 1) ≤ (b - a) * c?
  -- Wait: a*b + a*c ≤ b*c + a  <=>  a*(b - 1) ≤ (b - a) * c!
  -- Check b - a = 16*(2*k + 1)!
  -- So a*(b - 1) = 16*k^2 * (16*(k+1)^2 - 1), and (b - a)*c = 16*(2*k+1)*(2*k+1)^3!
  -- Cancel 16: k^2 * (16*(k+1)^2 - 1) ≤ (2*k+1)^4!
  -- Check: 16*k^4 + 32*k^3 + 15*k^2 ≤ 16*k^4 + 32*k^3 + 24*k^2 + 8*k + 1 — TRUE WITH 9*k^2 + 8*k + 1 TO SPARE!!
  have hmain : (16 * k ^ 2) * (16 * (k + 1) ^ 2 - 1) ≤
      (16 * (k + 1) ^ 2 - 16 * k ^ 2) * (2 * k + 1) ^ 3 := by
    have hba : 16 * (k + 1) ^ 2 - 16 * k ^ 2 = 16 * (2 * k + 1) := by
      rw [Nat.pow_two, Nat.pow_two]; grind
    rw [hba]
    have hpoly : k ^ 2 * (16 * (k + 1) ^ 2) ≤ (2 * k + 1) * (2 * k + 1) ^ 3 := by
      rw [Nat.pow_two, Nat.pow_two, Nat.pow_succ, Nat.pow_two]; grind
    have h1 : 16 * (k ^ 2 * (16 * (k + 1) ^ 2 - 1)) ≤ 16 * (k ^ 2 * (16 * (k + 1) ^ 2)) :=
      Nat.mul_le_mul_left 16 (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
    have h2 : 16 * (k ^ 2 * (16 * (k + 1) ^ 2)) ≤ 16 * ((2 * k + 1) * (2 * k + 1) ^ 3) :=
      Nat.mul_le_mul_left 16 hpoly
    calc (16 * k ^ 2) * (16 * (k + 1) ^ 2 - 1)
        = 16 * (k ^ 2 * (16 * (k + 1) ^ 2 - 1)) := by ac_rfl
      _ ≤ 16 * ((2 * k + 1) * (2 * k + 1) ^ 3) := Nat.le_trans h1 h2
      _ = 16 * (2 * k + 1) * (2 * k + 1) ^ 3 := by ac_rfl
  let a := 16 * k ^ 2
  let b := 16 * (k + 1) ^ 2
  let c := (2 * k + 1) ^ 3
  have hmain' : a * (b - 1) ≤ (b - a) * c := hmain
  have hab : a ≤ b := by dsimp [a, b]; exact Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by omega) 2)
  have h1 : (a - 1) * b * c + b * c = a * b * c := by
    calc (a - 1) * b * c + b * c = ((a - 1) + 1) * (b * c) := by grind
      _ = a * b * c := by rw [Nat.sub_add_cancel (by omega)]; ac_rfl
  have h2 : a * (b - 1) * (c - 1) + a * b + a * c = a * b * c + a := by
    have hb1 : b = (b - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
    have hc1 : c = (c - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
    calc a * (b - 1) * (c - 1) + a * b + a * c
        = a * (b - 1) * (c - 1) + a * ((b - 1) + 1) + a * ((c - 1) + 1) := by rw [← hb1, ← hc1]
      _ = a * ((b - 1) + 1) * ((c - 1) + 1) + a := by grind
      _ = a * b * c + a := by rw [← hb1, ← hc1]
  have h3 : a * b + a * c ≤ b * c + a := by
    have hd : a * (b - 1) + a = a * b := by
      calc a * (b - 1) + a = a * ((b - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ = a * b := by rw [Nat.sub_add_cancel (by omega)]
    have hbc : (b - a) * c + a * c = b * c := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hab]
    omega
  show (a - 1) * b * c ≤ a * (b - 1) * (c - 1)
  omega

/-- Pure-`Nat` telescoping product bound for strictly increasing odd numbers `≥ 2*k₀ + 1` (`k₀ ≥ 1`):
    `(16 * k₀^2 - 1) * listProd (L.map (·^3)) < 16 * k₀^2 * listProdPred (L.map (·^3))`. -/
theorem odd_cubes_prod_lt : ∀ (L : List Nat) (k₀ : Nat),
    1 ≤ k₀ →
    StrictlyInc L →
    (∀ p ∈ L, p % 2 = 1 ∧ 2 * k₀ + 1 ≤ p) →
    (16 * k₀ ^ 2 - 1) * listProd (L.map (· ^ 3)) <
    (16 * k₀ ^ 2) * listProdPred (L.map (· ^ 3)) := by
  intro L
  induction L with
  | nil =>
    intro k₀ hk₀ _ _
    simp only [List.map_nil, listProd, listProdPred, Nat.mul_one]
    have : 1 ≤ 16 * k₀ ^ 2 := Nat.mul_pos (by decide) (Nat.pow_pos hk₀)
    omega
  | cons p tl ih =>
    intro k₀ hk₀ hinc hall
    have ⟨hp_odd, hp_ge⟩ := hall p (List.Mem.head tl)
    let k := (p - 1) / 2
    have hp_eq : p = 2 * k + 1 := by omega
    have hk_ge : k₀ ≤ k := by omega
    have hk1 : 1 ≤ k := by omega
    -- By IH on `tl` with `k + 1`:
    have htl_all : ∀ q ∈ tl, q % 2 = 1 ∧ 2 * (k + 1) + 1 ≤ q := by
      intro q hq
      have hq_odd := (hall q (List.Mem.tail p hq)).1
      have hlt := strictlyInc_head_lt_mem hinc q hq
      exact ⟨hq_odd, by omega⟩
    have hih := ih (k + 1) (by omega) (strictlyInc_tail hinc) htl_all
    have hstep := odd_cube_telescope_step hk1
    -- Combine hstep and hih:
    have hstep_pos : 0 < (16 * k ^ 2) * (16 * (k + 1) ^ 2 - 1) * ((2 * k + 1) ^ 3 - 1) := by
      have h1 : 0 < 16 * k ^ 2 := Nat.mul_pos (by decide) (Nat.pow_pos hk1)
      have h2 : 0 < 16 * (k + 1) ^ 2 - 1 := by
        have : 16 ≤ 16 * (k + 1) ^ 2 := Nat.mul_le_mul_left 16 (Nat.pow_pos (by omega))
        omega
      have h3 : 0 < (2 * k + 1) ^ 3 - 1 := by
        have : 3 ≤ 2 * k + 1 := by omega
        have : 27 ≤ (2 * k + 1) ^ 3 := Nat.le_trans (by decide : 27 ≤ 3 ^ 3) (Nat.pow_le_pow_left this 3)
        omega
      exact Nat.mul_pos (Nat.mul_pos h1 h2) h3
    have hmul :
        ((16 * k ^ 2 - 1) * (16 * (k + 1) ^ 2) * (2 * k + 1) ^ 3) *
          ((16 * (k + 1) ^ 2 - 1) * listProd (tl.map (· ^ 3))) <
        ((16 * k ^ 2) * (16 * (k + 1) ^ 2 - 1) * ((2 * k + 1) ^ 3 - 1)) *
          ((16 * (k + 1) ^ 2) * listProdPred (tl.map (· ^ 3))) :=
      Nat.mul_lt_mul_of_le_of_lt hstep hih hstep_pos
    have hre :
        ((16 * (k + 1) ^ 2) * (16 * (k + 1) ^ 2 - 1)) *
          ((16 * k ^ 2 - 1) * listProd ((p :: tl).map (· ^ 3))) <
        ((16 * (k + 1) ^ 2) * (16 * (k + 1) ^ 2 - 1)) *
          ((16 * k ^ 2) * listProdPred ((p :: tl).map (· ^ 3))) := by
      simp only [List.map_cons, listProd, listProdPred]
      rw [hp_eq]
      calc ((16 * (k + 1) ^ 2) * (16 * (k + 1) ^ 2 - 1)) *
              ((16 * k ^ 2 - 1) * ((2 * k + 1) ^ 3 * listProd (tl.map (· ^ 3))))
          = ((16 * k ^ 2 - 1) * (16 * (k + 1) ^ 2) * (2 * k + 1) ^ 3) *
              ((16 * (k + 1) ^ 2 - 1) * listProd (tl.map (· ^ 3))) := by ac_rfl
        _ < ((16 * k ^ 2) * (16 * (k + 1) ^ 2 - 1) * ((2 * k + 1) ^ 3 - 1)) *
              ((16 * (k + 1) ^ 2) * listProdPred (tl.map (· ^ 3))) := hmul
        _ = ((16 * (k + 1) ^ 2) * (16 * (k + 1) ^ 2 - 1)) *
              ((16 * k ^ 2) * (((2 * k + 1) ^ 3 - 1) * listProdPred (tl.map (· ^ 3)))) := by ac_rfl
    have hk_lt := Nat.lt_of_mul_lt_mul_left hre
    -- Monotonicity from k to k₀ ≤ k: (16*k₀^2 - 1) * (16*k^2) ≤ (16*k₀^2) * (16*k^2 - 1)!
    have hmon : (16 * k₀ ^ 2 - 1) * (16 * k ^ 2) ≤ (16 * k₀ ^ 2) * (16 * k ^ 2 - 1) := by
      have hk02 : 16 * k₀ ^ 2 ≤ 16 * k ^ 2 := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hk_ge 2)
      have h1 : (16 * k₀ ^ 2 - 1) * (16 * k ^ 2) + 16 * k ^ 2 = (16 * k₀ ^ 2) * (16 * k ^ 2) := by
        calc (16 * k₀ ^ 2 - 1) * (16 * k ^ 2) + 16 * k ^ 2
            = ((16 * k₀ ^ 2 - 1) + 1) * (16 * k ^ 2) := by rw [Nat.add_mul, Nat.one_mul]
          _ = (16 * k₀ ^ 2) * (16 * k ^ 2) := by rw [Nat.sub_add_cancel (Nat.mul_pos (by decide) (Nat.pow_pos hk₀))]
      have h2 : (16 * k₀ ^ 2) * (16 * k ^ 2 - 1) + 16 * k₀ ^ 2 = (16 * k₀ ^ 2) * (16 * k ^ 2) := by
        calc (16 * k₀ ^ 2) * (16 * k ^ 2 - 1) + 16 * k₀ ^ 2
            = (16 * k₀ ^ 2) * ((16 * k ^ 2 - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ = (16 * k₀ ^ 2) * (16 * k ^ 2) := by rw [Nat.sub_add_cancel (Nat.mul_pos (by decide) (Nat.pow_pos hk1))]
      omega
    have hfinal :
        (16 * k ^ 2) * ((16 * k₀ ^ 2 - 1) * listProd ((p :: tl).map (· ^ 3))) <
        (16 * k ^ 2) * ((16 * k₀ ^ 2) * listProdPred ((p :: tl).map (· ^ 3))) := by
      have hstepA : ((16 * k₀ ^ 2 - 1) * (16 * k ^ 2)) * listProd ((p :: tl).map (· ^ 3)) ≤
          ((16 * k₀ ^ 2) * (16 * k ^ 2 - 1)) * listProd ((p :: tl).map (· ^ 3)) :=
        Nat.mul_le_mul_right _ hmon
      have hstepB : (16 * k₀ ^ 2) * ((16 * k ^ 2 - 1) * listProd ((p :: tl).map (· ^ 3))) <
          (16 * k₀ ^ 2) * ((16 * k ^ 2) * listProdPred ((p :: tl).map (· ^ 3))) :=
        Nat.mul_lt_mul_of_pos_left hk_lt (Nat.mul_pos (by decide) (Nat.pow_pos hk₀))
      calc (16 * k ^ 2) * ((16 * k₀ ^ 2 - 1) * listProd ((p :: tl).map (· ^ 3)))
          = ((16 * k₀ ^ 2 - 1) * (16 * k ^ 2)) * listProd ((p :: tl).map (· ^ 3)) := by ac_rfl
        _ ≤ ((16 * k₀ ^ 2) * (16 * k ^ 2 - 1)) * listProd ((p :: tl).map (· ^ 3)) := hstepA
        _ = (16 * k₀ ^ 2) * ((16 * k ^ 2 - 1) * listProd ((p :: tl).map (· ^ 3))) := by ac_rfl
        _ < (16 * k₀ ^ 2) * ((16 * k ^ 2) * listProdPred ((p :: tl).map (· ^ 3))) := hstepB
        _ = (16 * k ^ 2) * ((16 * k₀ ^ 2) * listProdPred ((p :: tl).map (· ^ 3))) := by ac_rfl
    exact Nat.lt_of_mul_lt_mul_left hfinal

/-! =========================================================================
    SECTION 2: LIST SORTING, SUBLIST PRODUCTS, AND FINAL UP-PHASE RATIO
    ========================================================================= -/

/-- `yVal N p := p ^ (vp p N + 1)`. -/
def yVal (N p : Nat) : Nat := p ^ (vp p N + 1)

theorem yVal_eq_mul (N p : Nat) : yVal N p = p ^ vp p N * p := Nat.pow_succ p (vp p N)

/-- Insertion sort by key `f : Nat → Nat`. -/
def insertBy (f : Nat → Nat) (x : Nat) : List Nat → List Nat
  | [] => [x]
  | a :: tl => if f x ≤ f a then x :: a :: tl else a :: insertBy f x tl

def sortBy (f : Nat → Nat) : List Nat → List Nat
  | [] => []
  | x :: tl => insertBy f x (sortBy f tl)

theorem insertBy_length (f : Nat → Nat) (x : Nat) (L : List Nat) :
    (insertBy f x L).length = L.length + 1 := by
  induction L with
  | nil => rfl
  | cons a tl ih =>
    unfold insertBy
    by_cases h : f x ≤ f a
    · simp [h]
    · simp [h, ih]

theorem sortBy_length (f : Nat → Nat) (L : List Nat) : (sortBy f L).length = L.length := by
  induction L with
  | nil => rfl
  | cons x tl ih => simp [sortBy, insertBy_length, ih]

theorem mem_insertBy_iff (f : Nat → Nat) (x y : Nat) (L : List Nat) :
    y ∈ insertBy f x L ↔ y = x ∨ y ∈ L := by
  induction L with
  | nil => simp [insertBy]
  | cons a tl ih =>
    unfold insertBy
    by_cases h : f x ≤ f a
    · simp [h]
    · simp only [h, ↓reduceIte, List.mem_cons, ih]
      constructor
      · rintro (rfl | rfl | hmem)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hmem)
      · rintro (rfl | rfl | hmem)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hmem)

theorem mem_sortBy_iff (f : Nat → Nat) (y : Nat) (L : List Nat) :
    y ∈ sortBy f L ↔ y ∈ L := by
  induction L with
  | nil => simp [sortBy]
  | cons x tl ih => simp [sortBy, mem_insertBy_iff, ih]

theorem nodup_insertBy (f : Nat → Nat) {x : Nat} {L : List Nat} (hnd : L.Nodup) (hnot : x ∉ L) :
    (insertBy f x L).Nodup := by
  induction L with
  | nil => simp [insertBy]
  | cons a tl ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha_not, hnd_tl⟩
    have hxa : x ≠ a := fun h => hnot (h ▸ List.Mem.head tl)
    have hnot_tl : x ∉ tl := fun h => hnot (List.Mem.tail a h)
    unfold insertBy
    by_cases h : f x ≤ f a
    · simp only [h, ↓reduceIte]
      exact List.nodup_cons.mpr ⟨hnot, List.nodup_cons.mpr ⟨ha_not, hnd_tl⟩⟩
    · simp only [h, ↓reduceIte]
      refine List.nodup_cons.mpr ⟨?_, ih hnd_tl hnot_tl⟩
      rw [mem_insertBy_iff]
      rintro (rfl | hatl)
      · exact hxa rfl
      · exact ha_not hatl

theorem nodup_sortBy (f : Nat → Nat) {L : List Nat} (hnd : L.Nodup) : (sortBy f L).Nodup := by
  induction L with
  | nil => simp [sortBy]
  | cons x tl ih =>
    rcases List.nodup_cons.mp hnd with ⟨hx, htl⟩
    exact nodup_insertBy f (ih htl) (by rw [mem_sortBy_iff]; exact hx)

theorem nondecreasing_map_insertBy (f : Nat → Nat) (x : Nat) {L : List Nat}
    (h : Nondecreasing (L.map f)) : Nondecreasing ((insertBy f x L).map f) := by
  induction L with
  | nil => simp [insertBy, Nondecreasing]
  | cons a tl ih =>
    unfold insertBy
    by_cases hle : f x ≤ f a
    · simp only [hle, ↓reduceIte, List.map_cons]
      exact ⟨hle, h⟩
    · simp only [hle, ↓reduceIte, List.map_cons]
      cases tl with
      | nil =>
        simp only [insertBy, List.map_cons, List.map_nil]
        exact ⟨by omega, trivial⟩
      | cons b rest =>
        simp only [List.map_cons] at h
        have htl := ih h.2
        unfold insertBy at htl ⊢
        by_cases hxb : f x ≤ f b
        · simp only [hxb, ↓reduceIte, List.map_cons] at htl ⊢
          exact ⟨by omega, htl⟩
        · simp only [hxb, ↓reduceIte, List.map_cons] at htl ⊢
          exact ⟨h.1, htl⟩

theorem nondecreasing_map_sortBy (f : Nat → Nat) (L : List Nat) :
    Nondecreasing ((sortBy f L).map f) := by
  induction L with
  | nil => simp [sortBy, Nondecreasing]
  | cons x tl ih => exact nondecreasing_map_insertBy f x ih

theorem strictlyInc_insertBy_id (x : Nat) {L : List Nat}
    (h : StrictlyInc L) (hnot : x ∉ L) : StrictlyInc (insertBy id x L) := by
  induction L with
  | nil => simp [insertBy, StrictlyInc]
  | cons a tl ih =>
    have hxa : x ≠ a := fun heq => hnot (heq ▸ List.Mem.head tl)
    have hnot_tl : x ∉ tl := fun hm => hnot (List.Mem.tail a hm)
    unfold insertBy
    by_cases hle : x ≤ a
    · simp only [id_eq, hle, ↓reduceIte]
      exact ⟨by omega, h⟩
    · simp only [id_eq, hle, ↓reduceIte]
      cases tl with
      | nil => simp only [insertBy]; exact ⟨by omega, trivial⟩
      | cons b rest =>
        have htl := ih h.2 hnot_tl
        unfold insertBy at htl ⊢
        by_cases hxb : x ≤ b
        · simp only [id_eq, hxb, ↓reduceIte] at htl ⊢
          exact ⟨by omega, htl⟩
        · simp only [id_eq, hxb, ↓reduceIte] at htl ⊢
          exact ⟨h.1, htl⟩

theorem strictlyInc_sortBy_id {L : List Nat} (hnd : L.Nodup) : StrictlyInc (sortBy id L) := by
  induction L with
  | nil => simp [sortBy, StrictlyInc]
  | cons x tl ih =>
    rcases List.nodup_cons.mp hnd with ⟨hx, htl⟩
    exact strictlyInc_insertBy_id x (ih htl) (by rw [mem_sortBy_iff]; exact hx)

/-- Order-invariance of `listProd (L.map f)` and `listProdPred (L.map f)` for `Nodup` lists. -/
theorem listProd_map_eq_of_nodup_iff (f : Nat → Nat) {L₁ L₂ : List Nat}
    (h1 : L₁.Nodup) (h2 : L₂.Nodup) (hiff : ∀ x, x ∈ L₁ ↔ x ∈ L₂) :
    listProd (L₁.map f) = listProd (L₂.map f) := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons y rest => exfalso; have h := (hiff y).mpr (by simp); simp at h
  | cons a rest ih =>
    rcases List.nodup_cons.mp h1 with ⟨ha_not, hnd_r⟩
    have ha2 : a ∈ L₂ := (hiff a).mp (by simp)
    have hsplit : ∀ (L : List Nat), L.Nodup → a ∈ L →
        listProd (L.map f) = f a * listProd ((L.filter fun x => x != a).map f) := by
      intro L hnd ha
      induction L with
      | nil => simp at ha
      | cons b tl ihl =>
        rcases List.nodup_cons.mp hnd with ⟨hb_not, hnd_tl⟩
        cases ha with
        | head =>
          have hf : tl.filter (fun x => x != a) = tl :=
            List.filter_eq_self.mpr fun x hx => by simp; intro h; exact hb_not (h ▸ hx)
          simp [listProd, hf]
        | tail _ ha' =>
          have hne : b ≠ a := fun h => hb_not (h ▸ ha')
          simp only [List.filter_cons, bne_iff_ne, ne_eq, hne, not_false_eq_true, ↓reduceIte, List.map_cons, listProd]
          rw [ihl hnd_tl ha']; ac_rfl
    rw [hsplit L₂ h2 ha2]
    have hih := ih hnd_r (List.Pairwise.filter _ h2) (fun x => by
      simp only [List.mem_filter]
      constructor
      · intro hx
        have hne : x ≠ a := fun h => ha_not (h ▸ hx)
        exact ⟨(hiff x).mp (by simp [hx]), bne_iff_ne.mpr hne⟩
      · rintro ⟨hx2, hne⟩
        have hne' : x ≠ a := bne_iff_ne.mp hne
        have hmem := (hiff x).mpr hx2
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hxr
        · exact absurd rfl hne'
        · exact hxr)
    simp only [List.map_cons, listProd, hih]

theorem listProdPred_map_eq_of_nodup_iff (f : Nat → Nat) {L₁ L₂ : List Nat}
    (h1 : L₁.Nodup) (h2 : L₂.Nodup) (hiff : ∀ x, x ∈ L₁ ↔ x ∈ L₂) :
    listProdPred (L₁.map f) = listProdPred (L₂.map f) := by
  have hconv : ∀ L : List Nat, listProdPred (L.map f) = listProd (L.map fun x => f x - 1) := by
    intro L; induction L with
    | nil => rfl
    | cons a tl ih => simp [listProdPred, listProd, ih]
  rw [hconv, hconv]
  exact listProd_map_eq_of_nodup_iff (fun x => f x - 1) h1 h2 hiff

theorem listProd_eq_of_nodup_iff {L₁ L₂ : List Nat}
    (h1 : L₁.Nodup) (h2 : L₂.Nodup) (hiff : ∀ x, x ∈ L₁ ↔ x ∈ L₂) :
    listProd L₁ = listProd L₂ := by
  have := listProd_map_eq_of_nodup_iff id h1 h2 hiff
  simpa using this

theorem listProdPred_eq_of_nodup_iff {L₁ L₂ : List Nat}
    (h1 : L₁.Nodup) (h2 : L₂.Nodup) (hiff : ∀ x, x ∈ L₁ ↔ x ∈ L₂) :
    listProdPred L₁ = listProdPred L₂ := by
  have := listProdPred_map_eq_of_nodup_iff id h1 h2 hiff
  simpa using this

/-- Monotonicity of `y / (y - 1)`: if `2 ≤ z ≤ y`, then `y * (z - 1) ≤ z * (y - 1)`. -/
theorem ratio_mono {z y : Nat} (hz : 2 ≤ z) (hzy : z ≤ y) :
    y * (z - 1) ≤ z * (y - 1) := by
  have h1 : y * (z - 1) + y = y * z := by
    calc y * (z - 1) + y = y * ((z - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = y * z := by rw [Nat.sub_add_cancel (by omega)]
  have h2 : z * (y - 1) + z = y * z := by
    calc z * (y - 1) + z = z * ((y - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = z * y := by rw [Nat.sub_add_cancel (by omega)]
      _ = y * z := Nat.mul_comm z y
  omega

/-- **Final Up-Phase Ratio Bound:**
    For any nodup list `D` of prime factors of an odd perfect number `N`,
    `10 * listProd (D.map (yVal N)) < 11 * listProdPred (D.map (yVal N))`. -/
theorem final_up_ratio_lt_11_10 {N : Nat} (hperf : IsOddPerfect N) {D : List Nat}
    (hnd : D.Nodup) (hsub : ∀ p ∈ D, p ∈ primeFactors N) :
    10 * listProd (D.map (yVal N)) < 11 * listProdPred (D.map (yVal N)) := by
  rcases euler_odd_perfect hperf with ⟨q, hq_mem, hq4, hvq4, heuler_rest⟩
  have hD_odd : ∀ p ∈ D, IsPrime p ∧ p % 2 = 1 ∧ 3 ≤ p := fun p hp =>
    odd_prime_of_mem_primeFactors hperf (hsub p hp)
  -- Split D into three disjoint parts: {q} ∩ D, {3} ∩ (D \ {q}), and rest (all ≥ 5, ≠ q).
  let D_noq := D.filter (fun p => p != q)
  let D_ge5 := D_noq.filter (fun p => p != 3)
  let D_ge5_sorted := sortBy id D_ge5
  have hnd_noq : D_noq.Nodup := List.Pairwise.filter _ hnd
  have hnd_ge5 : D_ge5.Nodup := List.Pairwise.filter _ hnd_noq
  have hinc_ge5 : StrictlyInc D_ge5_sorted := strictlyInc_sortBy_id hnd_ge5
  -- For every p ∈ D_ge5_sorted: p % 2 = 1, 5 ≤ p, and yVal N p ≥ p^3!
  have hge5_prop : ∀ p ∈ D_ge5_sorted, p % 2 = 1 ∧ 5 ≤ p ∧ p ^ 3 ≤ yVal N p := by
    intro p hp
    rw [mem_sortBy_iff] at hp
    have ⟨hp_noq, hp_ne3⟩ := List.mem_filter.mp hp
    have ⟨hp_D, hp_neq⟩ := List.mem_filter.mp hp_noq
    have hne3 : p ≠ 3 := bne_iff_ne.mp hp_ne3
    have hneq : p ≠ q := bne_iff_ne.mp hp_neq
    have ⟨_, hodd, h3⟩ := hD_odd p hp_D
    have h5 : 5 ≤ p := by omega
    have hv2 : 2 ≤ vp p N := (heuler_rest p (hsub p hp_D) hneq).1
    have hy3 : p ^ 3 ≤ yVal N p := by
      unfold yVal; exact Nat.pow_le_pow_right (by omega) (by omega)
    exact ⟨hodd, h5, hy3⟩
  -- Step 1: 63 * listProd (D_ge5.map (yVal N)) < 64 * listProdPred (D_ge5.map (yVal N))!
  have hge5_ratio : 63 * listProd (D_ge5.map (yVal N)) < 64 * listProdPred (D_ge5.map (yVal N)) := by
    have heq1 : listProd (D_ge5.map (yVal N)) = listProd (D_ge5_sorted.map (yVal N)) :=
      listProd_map_eq_of_nodup_iff (yVal N) hnd_ge5 (nodup_sortBy id hnd_ge5)
        (fun x => (mem_sortBy_iff id x D_ge5).symm)
    have heq2 : listProdPred (D_ge5.map (yVal N)) = listProdPred (D_ge5_sorted.map (yVal N)) :=
      listProdPred_map_eq_of_nodup_iff (yVal N) hnd_ge5 (nodup_sortBy id hnd_ge5)
        (fun x => (mem_sortBy_iff id x D_ge5).symm)
    rw [heq1, heq2]
    have hcube := odd_cubes_prod_lt D_ge5_sorted 2 (by decide) hinc_ge5
      (fun p hp => ⟨(hge5_prop p hp).1, (hge5_prop p hp).2.1⟩)
    -- Compare yVal N p ≥ p^3 factor by factor:
    have hcomp : ∀ L : List Nat, (∀ p ∈ L, 2 ≤ p ^ 3 ∧ p ^ 3 ≤ yVal N p) →
        listProd (L.map (yVal N)) * listProdPred (L.map (· ^ 3)) ≤
        listProd (L.map (· ^ 3)) * listProdPred (L.map (yVal N)) := by
      intro L hL
      induction L with
      | nil => simp [listProd, listProdPred]
      | cons a tl ih =>
        have ha := hL a (List.Mem.head tl)
        have htl := ih (fun x hx => hL x (List.Mem.tail a hx))
        have h1 := ratio_mono ha.1 ha.2
        simp only [List.map_cons, listProd, listProdPred]
        calc (yVal N a * listProd (tl.map (yVal N))) * ((a ^ 3 - 1) * listProdPred (tl.map (· ^ 3)))
            = (yVal N a * (a ^ 3 - 1)) * (listProd (tl.map (yVal N)) * listProdPred (tl.map (· ^ 3))) := by ac_rfl
          _ ≤ (a ^ 3 * (yVal N a - 1)) * (listProd (tl.map (· ^ 3)) * listProdPred (tl.map (yVal N))) :=
              Nat.mul_le_mul h1 htl
          _ = (a ^ 3 * listProd (tl.map (· ^ 3))) * ((yVal N a - 1) * listProdPred (tl.map (yVal N))) := by ac_rfl
    have hcm := hcomp D_ge5_sorted (fun p hp => by
      have ⟨_, h5, hy⟩ := hge5_prop p hp
      exact ⟨Nat.le_trans (by omega) (Nat.le_self_pow (by decide) p), hy⟩)
    have hmul :
        (listProd (D_ge5_sorted.map (· ^ 3)) * listProdPred (D_ge5_sorted.map (· ^ 3))) *
          (63 * listProd (D_ge5_sorted.map (yVal N))) <
        (listProd (D_ge5_sorted.map (· ^ 3)) * listProdPred (D_ge5_sorted.map (· ^ 3))) *
          (64 * listProdPred (D_ge5_sorted.map (yVal N))) := by
      have h63 : (16 * 2 ^ 2 - 1) = 63 := rfl
      have h64 : 16 * 2 ^ 2 = 64 := rfl
      rw [h63, h64] at hcube
      have h1 : (63 * listProd (D_ge5_sorted.map (· ^ 3))) *
            (listProd (D_ge5_sorted.map (yVal N)) * listProdPred (D_ge5_sorted.map (· ^ 3))) <
          (64 * listProdPred (D_ge5_sorted.map (· ^ 3))) *
            (listProd (D_ge5_sorted.map (· ^ 3)) * listProdPred (D_ge5_sorted.map (yVal N))) :=
        Nat.mul_lt_mul_of_lt_of_le hcube hcm
          (Nat.mul_pos
            (listProd_pos (fun x hx => by
              rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
              have := (hge5_prop p hp).2.1; exact Nat.pow_pos (by omega)))
            (listProdPred_pos (fun x hx => by
              rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
              have := (hge5_prop p hp).2; exact Nat.le_trans (by omega) (Nat.le_trans (Nat.le_self_pow (by decide) p) this.2))))
      calc (listProd (D_ge5_sorted.map (· ^ 3)) * listProdPred (D_ge5_sorted.map (· ^ 3))) *
              (63 * listProd (D_ge5_sorted.map (yVal N)))
          = (63 * listProd (D_ge5_sorted.map (· ^ 3))) *
              (listProd (D_ge5_sorted.map (yVal N)) * listProdPred (D_ge5_sorted.map (· ^ 3))) := by ac_rfl
        _ < (64 * listProdPred (D_ge5_sorted.map (· ^ 3))) *
              (listProd (D_ge5_sorted.map (· ^ 3)) * listProdPred (D_ge5_sorted.map (yVal N))) := h1
        _ = (listProd (D_ge5_sorted.map (· ^ 3)) * listProdPred (D_ge5_sorted.map (· ^ 3))) *
              (64 * listProdPred (D_ge5_sorted.map (yVal N))) := by ac_rfl
    exact Nat.lt_of_mul_lt_mul_left hmul
  -- Step 2: Account for optional `3 ∈ D_noq` (factor ≤ 27/26):
  have hnoq_ratio : (26 * 63) * listProd (D_noq.map (yVal N)) <
      (27 * 64) * listProdPred (D_noq.map (yVal N)) := by
    by_cases h3in : 3 ∈ D_noq
    · have h3_neq : 3 ≠ q := bne_iff_ne.mp (List.mem_filter.mp h3in).2
      have h3_D : 3 ∈ D := (List.mem_filter.mp h3in).1
      have hv3 : 2 ≤ vp 3 N := (heuler_rest 3 (hsub 3 h3_D) h3_neq).1
      have hy3 : 27 ≤ yVal N 3 := by
        unfold yVal; exact Nat.le_trans (by decide : 27 ≤ 3 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
      have h3rat := ratio_mono (by decide : 2 ≤ 27) hy3
      have hiff3 : ∀ x, x ∈ D_noq ↔ x ∈ (3 :: D_ge5) := fun x => by
        simp only [List.mem_cons, D_ge5, List.mem_filter, bne_iff_ne]
        constructor
        · intro hx; by_cases hx3 : x = 3; (· exact Or.inl hx3); exact Or.inr ⟨hx, hx3⟩
        · rintro (rfl | ⟨hx, _⟩); (· exact h3in); exact hx
      have hnd3 : (3 :: D_ge5).Nodup :=
        List.nodup_cons.mpr ⟨fun h => (bne_iff_ne.mp (List.mem_filter.mp h).2) rfl, hnd_ge5⟩
      rw [listProd_map_eq_of_nodup_iff (yVal N) hnd_noq hnd3 hiff3,
          listProdPred_map_eq_of_nodup_iff (yVal N) hnd_noq hnd3 hiff3]
      simp only [List.map_cons, listProd, listProdPred]
      calc (26 * 63) * (yVal N 3 * listProd (D_ge5.map (yVal N)))
          = (yVal N 3 * 26) * (63 * listProd (D_ge5.map (yVal N))) := by ac_rfl
        _ < (27 * (yVal N 3 - 1)) * (64 * listProdPred (D_ge5.map (yVal N))) :=
            Nat.mul_lt_mul_of_le_of_lt h3rat hge5_ratio (Nat.mul_pos (by decide) (by omega))
        _ = (27 * 64) * ((yVal N 3 - 1) * listProdPred (D_ge5.map (yVal N))) := by ac_rfl
    · have hiff3 : ∀ x, x ∈ D_noq ↔ x ∈ D_ge5 := fun x => by
        simp only [D_ge5, List.mem_filter, bne_iff_ne]
        exact ⟨fun hx => ⟨hx, fun h => h3in (h ▸ hx)⟩, fun h => h.1⟩
      rw [listProd_map_eq_of_nodup_iff (yVal N) hnd_noq hnd_ge5 hiff3,
          listProdPred_map_eq_of_nodup_iff (yVal N) hnd_noq hnd_ge5 hiff3]
      calc (26 * 63) * listProd (D_ge5.map (yVal N))
          = 26 * (63 * listProd (D_ge5.map (yVal N))) := by ac_rfl
        _ < 26 * (64 * listProdPred (D_ge5.map (yVal N))) := Nat.mul_lt_mul_of_pos_left hge5_ratio (by decide)
        _ ≤ 27 * (64 * listProdPred (D_ge5.map (yVal N))) := Nat.mul_le_mul_right _ (by decide)
        _ = (27 * 64) * listProdPred (D_ge5.map (yVal N)) := by ac_rfl
  -- Step 3: Account for optional `q ∈ D` (factor ≤ 25/24):
  -- Total factor ≤ (25 * 27 * 64) / (24 * 26 * 63) = 43200 / 39312 = 100 / 91 < 11 / 10!
  have hfull_ratio : (24 * 26 * 63) * listProd (D.map (yVal N)) <
      (25 * 27 * 64) * listProdPred (D.map (yVal N)) := by
    by_cases hqin : q ∈ D
    · have ⟨hq_p, _, hq3⟩ := hD_odd q hqin
      have hq5 : 5 ≤ q := by omega
      have hvq1 : 1 ≤ vp q N := by omega
      have hyq : 25 ≤ yVal N q := by
        unfold yVal; exact Nat.le_trans (by decide : 25 ≤ 5 ^ 2)
          (Nat.le_trans (Nat.pow_le_pow_left hq5 2) (Nat.pow_le_pow_right (by omega) (by omega)))
      have hqrat := ratio_mono (by decide : 2 ≤ 25) hyq
      have hiffq : ∀ x, x ∈ D ↔ x ∈ (q :: D_noq) := fun x => by
        simp only [List.mem_cons, D_noq, List.mem_filter, bne_iff_ne]
        constructor
        · intro hx; by_cases hxq : x = q; (· exact Or.inl hxq); exact Or.inr ⟨hx, hxq⟩
        · rintro (rfl | ⟨hx, _⟩); (· exact hqin); exact hx
      have hndq : (q :: D_noq).Nodup :=
        List.nodup_cons.mpr ⟨fun h => (bne_iff_ne.mp (List.mem_filter.mp h).2) rfl, hnd_noq⟩
      rw [listProd_map_eq_of_nodup_iff (yVal N) hnd hndq hiffq,
          listProdPred_map_eq_of_nodup_iff (yVal N) hnd hndq hiffq]
      simp only [List.map_cons, listProd, listProdPred]
      calc (24 * 26 * 63) * (yVal N q * listProd (D_noq.map (yVal N)))
          = (yVal N q * 24) * ((26 * 63) * listProd (D_noq.map (yVal N))) := by ac_rfl
        _ < (25 * (yVal N q - 1)) * ((27 * 64) * listProdPred (D_noq.map (yVal N))) :=
            Nat.mul_lt_mul_of_le_of_lt hqrat hnoq_ratio (Nat.mul_pos (by decide) (by omega))
        _ = (25 * 27 * 64) * ((yVal N q - 1) * listProdPred (D_noq.map (yVal N))) := by ac_rfl
    · have hiffq : ∀ x, x ∈ D ↔ x ∈ D_noq := fun x => by
        simp only [D_noq, List.mem_filter, bne_iff_ne]
        exact ⟨fun hx => ⟨hx, fun h => hqin (h ▸ hx)⟩, fun h => h.1⟩
      rw [listProd_map_eq_of_nodup_iff (yVal N) hnd hnd_noq hiffq,
          listProdPred_map_eq_of_nodup_iff (yVal N) hnd hnd_noq hiffq]
      calc (24 * 26 * 63) * listProd (D_noq.map (yVal N))
          = 24 * ((26 * 63) * listProd (D_noq.map (yVal N))) := by ac_rfl
        _ < 24 * ((27 * 64) * listProdPred (D_noq.map (yVal N))) := Nat.mul_lt_mul_of_pos_left hnoq_ratio (by decide)
        _ ≤ 25 * ((27 * 64) * listProdPred (D_noq.map (yVal N))) := Nat.mul_le_mul_right _ (by decide)
        _ = (25 * 27 * 64) * listProdPred (D_noq.map (yVal N)) := by ac_rfl
  -- Compare 10 * (25 * 27 * 64) = 432000 < 432432 = 11 * (24 * 26 * 63)!
  have hconst : 10 * (25 * 27 * 64) ≤ 11 * (24 * 26 * 63) := by decide
  have h1 : (24 * 26 * 63) * (10 * listProd (D.map (yVal N))) <
      (24 * 26 * 63) * (11 * listProdPred (D.map (yVal N))) := by
    calc (24 * 26 * 63) * (10 * listProd (D.map (yVal N)))
        = 10 * ((24 * 26 * 63) * listProd (D.map (yVal N))) := by ac_rfl
      _ < 10 * ((25 * 27 * 64) * listProdPred (D.map (yVal N))) := Nat.mul_lt_mul_of_pos_left hfull_ratio (by decide)
      _ = (10 * (25 * 27 * 64)) * listProdPred (D.map (yVal N)) := by ac_rfl
      _ ≤ (11 * (24 * 26 * 63)) * listProdPred (D.map (yVal N)) := Nat.mul_le_mul_right _ hconst
      _ = (24 * 26 * 63) * (11 * listProdPred (D.map (yVal N))) := by ac_rfl
  exact Nat.lt_of_mul_lt_mul_left h1

/-! =========================================================================
    SECTION 3: ALTERNATING DOWN/UP STATE MACHINE & 2-ADIC NON-EQUALITY
    ========================================================================= -/

/-- State integers `A(T, D) = σ(blockProd T) * ∏ D` and `B(T, D) = 2 * blockProd T * ∏ (p - 1)`. -/
def stateA (N : Nat) (T D : List Nat) : Nat := sigma (blockProd N T) * listProd D
def stateB (N : Nat) (T D : List Nat) : Nat := 2 * blockProd N T * listProdPred D

/-- Valid partition of `primeFactors N` into fixed prime powers `T`, peeled primes `D`, unpeeled `R`. -/
structure ValidState (N : Nat) (T D R : List Nat) : Prop where
  nd : (T ++ D ++ R).Nodup
  mem_iff : ∀ p, p ∈ T ++ D ++ R ↔ p ∈ primeFactors N

theorem validState_len {N : Nat} {T D R : List Nat} (hv : ValidState N T D R) :
    T.length + D.length + R.length = omega N := by
  have hnd_pf := strictlyInc_nodup (strictlyInc_primeFactors N)
  have h1 : (T ++ D ++ R).length = (primeFactors N).length := by
    -- Nodup lists with same elements have equal length!
    have hgen : ∀ (L₁ L₂ : List Nat), L₁.Nodup → L₂.Nodup → (∀ x, x ∈ L₁ ↔ x ∈ L₂) → L₁.length = L₂.length := by
      intro L₁
      induction L₁ with
      | nil =>
        intro L₂ _ _ hiff
        cases L₂ with
        | nil => rfl
        | cons y _ => exfalso; have := (hiff y).mpr (by simp); simp at this
      | cons a tl ih =>
        intro L₂ h1 h2 hiff
        rcases List.nodup_cons.mp h1 with ⟨ha_not, hnd_tl⟩
        have ha2 : a ∈ L₂ := (hiff a).mp (by simp)
        have hlen_filt : ∀ (L : List Nat), L.Nodup → a ∈ L →
            L.length = (L.filter fun x => x != a).length + 1 := by
          intro L hnd ha
          induction L with
          | nil => simp at ha
          | cons b rest ihl =>
            rcases List.nodup_cons.mp hnd with ⟨hb, hr⟩
            cases ha with
            | head =>
              have hf : rest.filter (fun x => x != a) = rest :=
                List.filter_eq_self.mpr fun x hx => by simp; intro h; exact hb (h ▸ hx)
              simp [hf]
            | tail _ ha' =>
              have hne : b ≠ a := fun h => hb (h ▸ ha')
              simp only [List.filter_cons, bne_iff_ne, ne_eq, hne, not_false_eq_true, ↓reduceIte, List.length_cons]
              have := ihl hr ha'; omega
        rw [hlen_filt L₂ h2 ha2]
        have hih := ih (L₂.filter fun x => x != a) hnd_tl (List.Pairwise.filter _ h2) (fun x => by
          simp only [List.mem_filter, bne_iff_ne]
          constructor
          · intro hx; exact ⟨(hiff x).mp (by simp [hx]), fun h => ha_not (h ▸ hx)⟩
          · rintro ⟨hx2, hne⟩
            rcases List.mem_cons.mp ((hiff x).mpr hx2) with rfl | hxt
            · exact absurd rfl hne
            · exact hxt)
        simp [hih]
    exact hgen (T ++ D ++ R) (primeFactors N) hv.nd hnd_pf hv.mem_iff
  simp only [List.length_append] at h1
  exact h1

theorem validState_sub {N : Nat} {T D R : List Nat} (hv : ValidState N T D R) :
    (∀ p ∈ T, p ∈ primeFactors N) ∧ (∀ p ∈ D, p ∈ primeFactors N) ∧ (∀ p ∈ R, p ∈ primeFactors N) :=
  ⟨fun p hp => (hv.mem_iff p).mp (List.mem_append_left R (List.mem_append_left D hp)),
   fun p hp => (hv.mem_iff p).mp (List.mem_append_left R (List.mem_append_right T hp)),
   fun p hp => (hv.mem_iff p).mp (List.mem_append_right (T ++ D) hp)⟩

theorem validState_nodups {N : Nat} {T D R : List Nat} (hv : ValidState N T D R) :
    T.Nodup ∧ D.Nodup ∧ R.Nodup := by
  have h1 := List.nodup_append.mp hv.nd
  have h2 := List.nodup_append.mp h1.1
  exact ⟨h2.1, h2.2.1, h1.2.1⟩

/-- Fundamental exact ratio identity for any `ValidState N T D R`:
    `stateB N T D * listProd (D.map (yVal N)) * blockProd N R =
     stateA N T D * listProdPred (D.map (yVal N)) * sigma (blockProd N R)`. -/
theorem state_ratio_eq {N : Nat} (hperf : IsOddPerfect N) {T D R : List Nat} (hv : ValidState N T D R) :
    stateB N T D * listProd (D.map (yVal N)) * blockProd N R =
    stateA N T D * listProdPred (D.map (yVal N)) * sigma (blockProd N R) := by
  have hsub := validState_sub hv
  have hnd := validState_nodups hv
  have hpr : ∀ p ∈ T ++ D ++ R, IsPrime p := fun p hp =>
    (odd_prime_of_mem_primeFactors hperf ((hv.mem_iff p).mp hp)).1
  have hT_pr : ∀ p ∈ T, IsPrime p := fun p hp => (odd_prime_of_mem_primeFactors hperf (hsub.1 p hp)).1
  have hD_pr : ∀ p ∈ D, IsPrime p := fun p hp => (odd_prime_of_mem_primeFactors hperf (hsub.2.1 p hp)).1
  have hR_pr : ∀ p ∈ R, IsPrime p := fun p hp => (odd_prime_of_mem_primeFactors hperf (hsub.2.2 p hp)).1
  -- N = blockProd N T * blockProd N D * blockProd N R and sigma N = sigma T * sigma D * sigma R!
  have hN_fac : N = blockProd N T * blockProd N D * blockProd N R := by
    calc N = blockProd N (primeFactors N) := eq_blockProd_primeFactors hperf.1
      _ = blockProd N (T ++ D ++ R) :=
          blockProd_eq_of_nodup_iff (strictlyInc_nodup (strictlyInc_primeFactors N)) hv.nd (fun p => (hv.mem_iff p).symm)
      _ = blockProd N T * blockProd N D * blockProd N R := by rw [blockProd_append, blockProd_append]
  have hcop_TD : Nat.gcd (blockProd N T) (blockProd N D) = 1 := by
    have hdisj := (List.nodup_append.mp (List.nodup_append.mp hv.nd).1).2.2
    exact coprime_blockProd_disjoint hT_pr hD_pr (fun p hp hpD => hdisj p hp p hpD rfl)
  have hcop_TDR : Nat.gcd (blockProd N T * blockProd N D) (blockProd N R) = 1 := by
    have hdisj := (List.nodup_append.mp hv.nd).2.2
    rw [← blockProd_append]
    exact coprime_blockProd_disjoint
      (fun p hp => by rcases List.mem_append.mp hp with h | h; exact hT_pr p h; exact hD_pr p h)
      hR_pr (fun p hp hpR => hdisj p hp p hpR rfl)
  have hsig_fac : sigma (blockProd N T) * sigma (blockProd N D) * sigma (blockProd N R) =
      2 * (blockProd N T * blockProd N D * blockProd N R) := by
    have h1 := sigma_mul_coprime (Nat.mul_pos (blockProd_pos hT_pr) (blockProd_pos hD_pr)) (blockProd_pos hR_pr) hcop_TDR
    have h2 := sigma_mul_coprime (blockProd_pos hT_pr) (blockProd_pos hD_pr) hcop_TD
    rw [h2] at h1
    rw [← h1, ← hN_fac, hperf.2.2, hN_fac]
  -- Key list identities on `D`:
  --   listProdPred D * sigma (blockProd N D) = listProdPred (D.map (yVal N))
  --   listProd D * blockProd N D = listProd (D.map (yVal N))
  have hD_y : listProd D * blockProd N D = listProd (D.map (yVal N)) := by
    have hgen : ∀ L : List Nat, listProd L * blockProd N L = listProd (L.map (yVal N)) := by
      intro L; induction L with
      | nil => simp [listProd, blockProd]
      | cons p tl ih =>
        simp only [List.map_cons, listProd, blockProd]
        calc (p * listProd tl) * (p ^ vp p N * blockProd N tl)
            = (p ^ vp p N * p) * (listProd tl * blockProd N tl) := by ac_rfl
          _ = yVal N p * listProd (tl.map (yVal N)) := by rw [← yVal_eq_mul, ih]
    exact hgen D
  have hD_sig : listProdPred D * sigma (blockProd N D) = listProdPred (D.map (yVal N)) := by
    rw [sigma_blockProd hnd.2.1 hD_pr]
    have hgen : ∀ L : List Nat, (∀ p ∈ L, 2 ≤ p) →
        listProdPred L * L.foldr (fun p acc => sigmaPow p (vp p N) * acc) 1 =
        listProdPred (L.map (yVal N)) := by
      intro L hL; induction L with
      | nil => simp [listProdPred]
      | cons p tl ih =>
        have hp2 := hL p (List.Mem.head tl)
        have htl := ih (fun x hx => hL x (List.Mem.tail p hx))
        have h1 := sigmaPow_mul_pred p (vp p N) (by omega)
        have hsub : (p - 1) * sigmaPow p (vp p N) = yVal N p - 1 := by unfold yVal; omega
        simp only [List.map_cons, listProdPred, List.foldr]
        calc ((p - 1) * listProdPred tl) * (sigmaPow p (vp p N) * tl.foldr (fun p acc => sigmaPow p (vp p N) * acc) 1)
            = ((p - 1) * sigmaPow p (vp p N)) *
                (listProdPred tl * tl.foldr (fun p acc => sigmaPow p (vp p N) * acc) 1) := by ac_rfl
          _ = (yVal N p - 1) * listProdPred (tl.map (yVal N)) := by rw [hsub, htl]
    exact hgen D (fun p hp => (hD_pr p hp).1)
  -- Multiply `hsig_fac` by `listProd D * listProdPred D`:
  unfold stateA stateB
  calc (2 * blockProd N T * listProdPred D) * listProd (D.map (yVal N)) * blockProd N R
      = (2 * (blockProd N T * blockProd N D * blockProd N R)) * (listProd D * listProdPred D) := by
          rw [← hD_y]; ac_rfl
    _ = (sigma (blockProd N T) * sigma (blockProd N D) * sigma (blockProd N R)) * (listProd D * listProdPred D) := by
          rw [← hsig_fac]
    _ = (sigma (blockProd N T) * listProd D) * (listProdPred D * sigma (blockProd N D)) * sigma (blockProd N R) := by ac_rfl
    _ = (sigma (blockProd N T) * listProd D) * listProdPred (D.map (yVal N)) * sigma (blockProd N R) := by
          rw [hD_sig]

/-- **2-adic Non-Equality:** For any valid state with `D ≠ [] ∨ R ≠ []`, `stateA N T D ≠ stateB N T D`. -/
theorem state_A_ne_B {N : Nat} (hperf : IsOddPerfect N) {T D R : List Nat}
    (hv : ValidState N T D R) (hrem : D ≠ [] ∨ R ≠ []) :
    stateA N T D ≠ stateB N T D := by
  have hsub := validState_sub hv
  have hnd := validState_nodups hv
  cases hD : D with
  | nil =>
    have hR : R ≠ [] := by rcases hrem with h | h; exact absurd hD h; exact h
    have hrat := state_ratio_eq hperf hv
    rw [hD] at hrat
    simp only [List.map_nil, listProd, listProdPred, Nat.mul_one] at hrat
    have hR_pr : ∀ p ∈ R, IsPrime p := fun p hp => (odd_prime_of_mem_primeFactors hperf (hsub.2.2 p hp)).1
    have hR_gt1 : 1 < blockProd N R := by
      cases hRc : R with
      | nil => exact absurd hRc hR
      | cons r tl =>
        simp only [blockProd]
        have hr_mem : r ∈ primeFactors N := hsub.2.2 r (by rw [hRc]; exact List.Mem.head tl)
        have ⟨hrp, _, hr3⟩ := odd_prime_of_mem_primeFactors hperf hr_mem
        have hvr : 1 ≤ vp r N := vp_pos_of_dvd hrp hperf.1 ((mem_primeFactors_iff hperf.1).mp hr_mem).2
        have hpow : 3 ≤ r ^ vp r N := Nat.le_trans hr3 (Nat.le_self_pow (by omega) r)
        have htl : 1 ≤ blockProd N tl := blockProd_pos (fun p hp => hR_pr p (by rw [hRc]; exact List.Mem.tail r hp))
        have := Nat.mul_le_mul hpow htl
        omega
    have hsig_gt := sigma_gt_self hR_gt1
    have hA_pos : 0 < stateA N T [] := by
      unfold stateA; simp only [listProd, Nat.mul_one]
      exact sigma_pos (blockProd_pos (fun p hp => (odd_prime_of_mem_primeFactors hperf (hsub.1 p hp)).1))
    intro heq
    rw [heq] at hrat
    have hmul : stateB N T [] * blockProd N R < stateB N T [] * sigma (blockProd N R) :=
      Nat.mul_lt_mul_of_pos_left hsig_gt (heq ▸ hA_pos)
    omega
  | cons p dtl =>
    -- 4 ∣ stateB (since p is odd => 2 ∣ p - 1 => 4 ∣ 2 * (p - 1)), while ¬ 4 ∣ stateA!
    have ⟨_, hp_odd, _⟩ := odd_prime_of_mem_primeFactors hperf (hsub.2.1 p (by rw [hD]; exact List.Mem.head dtl))
    have h4_B : 4 ∣ stateB N T (p :: dtl) := by
      unfold stateB; simp only [listProdPred]
      have h2 : 2 ∣ p - 1 := ⟨(p - 1) / 2, by omega⟩
      rcases h2 with ⟨t, ht⟩
      exact ⟨blockProd N T * t * listProdPred dtl, by rw [ht]; ac_rfl⟩
    have h4_nd_A : ¬ 4 ∣ stateA N T (p :: dtl) := by
      unfold stateA
      -- sigma (blockProd N T) ∣ sigma N = 2 * N (with N odd, so ¬ 4 ∣ sigma (blockProd N T)),
      -- and listProd (p :: dtl) is odd!
      have hlist_odd : listProd (p :: dtl) % 2 = 1 := by
        have hgen : ∀ L : List Nat, (∀ x ∈ L, x % 2 = 1) → listProd L % 2 = 1 := by
          intro L; induction L with
          | nil => intro _; simp [listProd]
          | cons a rest ih =>
            intro ho; simp only [listProd]
            rw [Nat.mul_mod, ho a (List.Mem.head rest), ih (fun x hx => ho x (List.Mem.tail a hx))]
        exact hgen (p :: dtl) (fun x hx => (odd_prime_of_mem_primeFactors hperf (hsub.2.1 x (hD ▸ hx))).2.1)
      have hsigT_dvd : sigma (blockProd N T) ∣ 2 * N := by
        rw [← hperf.2.2]
        have hT_pr : ∀ r ∈ T, IsPrime r := fun r hr => (odd_prime_of_mem_primeFactors hperf (hsub.1 r hr)).1
        have hDR_pr : ∀ r ∈ (D ++ R), IsPrime r := fun r hr => by
          rcases List.mem_append.mp hr with h | h
          · exact (odd_prime_of_mem_primeFactors hperf (hsub.2.1 r h)).1
          · exact (odd_prime_of_mem_primeFactors hperf (hsub.2.2 r h)).1
        have hN_fac : N = blockProd N T * blockProd N (D ++ R) := by
          calc N = blockProd N (primeFactors N) := eq_blockProd_primeFactors hperf.1
            _ = blockProd N (T ++ D ++ R) :=
                blockProd_eq_of_nodup_iff (strictlyInc_nodup (strictlyInc_primeFactors N)) hv.nd (fun r => (hv.mem_iff r).symm)
            _ = blockProd N (T ++ (D ++ R)) := by rw [List.append_assoc]
            _ = blockProd N T * blockProd N (D ++ R) := blockProd_append N T (D ++ R)
        have hcop : Nat.gcd (blockProd N T) (blockProd N (D ++ R)) = 1 := by
          have hnd' : (T ++ (D ++ R)).Nodup := by rw [← List.append_assoc]; exact hv.nd
          have hdisj := (List.nodup_append.mp hnd').2.2
          exact coprime_blockProd_disjoint hT_pr hDR_pr (fun r hr hr' => hdisj r hr r hr' rfl)
        have hsig_eq : sigma N = sigma (blockProd N T) * sigma (blockProd N (D ++ R)) := by
          calc sigma N = sigma (blockProd N T * blockProd N (D ++ R)) := congrArg sigma hN_fac
            _ = sigma (blockProd N T) * sigma (blockProd N (D ++ R)) :=
                sigma_mul_coprime (blockProd_pos hT_pr) (blockProd_pos hDR_pr) hcop
        rw [hsig_eq]
        exact Nat.dvd_mul_right _ _
      intro h4A
      have h4_sigT : 4 ∣ sigma (blockProd N T) := by
        have hcop4 : Nat.gcd 4 (listProd (p :: dtl)) = 1 := by
          have h2 : Nat.gcd 2 (listProd (p :: dtl)) = 1 := by
            rw [Nat.gcd_rec, hlist_odd]
            rfl
          have h4eq : (4 : Nat) = 2 ^ 2 := rfl
          rw [h4eq]
          exact Nat.Coprime.pow_left 2 h2
        exact Nat.Coprime.dvd_of_dvd_mul_right hcop4 h4A
      have h4_2N := Nat.dvd_trans h4_sigT hsigT_dvd
      have hmod4 : (2 * N) % 4 = 0 := Nat.mod_eq_zero_of_dvd h4_2N
      have := hperf.2.1
      omega
    intro heq
    exact h4_nd_A (heq ▸ h4_B)

/-- Helper: find the minimal nonempty prefix `1 ≤ m ≤ xs.length` where `B * listProdPred (xs.take m) ≤ A * listProd (xs.take m)`. -/
theorem find_min_crossing : ∀ (xs : List Nat) (A B : Nat),
    xs ≠ [] →
    A < B →
    (∀ x ∈ xs, 2 ≤ x) →
    B * listProdPred xs ≤ A * listProd xs →
    ∃ m, 1 ≤ m ∧ m ≤ xs.length ∧
      A * listProd (xs.take (m - 1)) < B * listProdPred (xs.take (m - 1)) ∧
      B * listProdPred (xs.take m) ≤ A * listProd (xs.take m) := by
  intro xs
  induction xs with
  | nil => intro _ _ hne; exact absurd rfl hne
  | cons x tl ih =>
    intro A B _ hAB hx2 hfull
    by_cases h1 : B * (x - 1) ≤ A * x
    · refine ⟨1, by decide, by simp, ?_, ?_⟩
      · simpa [listProd, listProdPred] using hAB
      · simpa [listProd, listProdPred] using h1
    · have hAB1 : A * x < B * (x - 1) := by omega
      cases tl with
      | nil =>
        simp only [listProd, listProdPred, Nat.mul_one] at hfull
        omega
      | cons y rest =>
        have htl_full : (B * (x - 1)) * listProdPred (y :: rest) ≤ (A * x) * listProd (y :: rest) := by
          simp only [listProd, listProdPred] at hfull
          calc (B * (x - 1)) * listProdPred (y :: rest) = B * ((x - 1) * listProdPred (y :: rest)) := by ac_rfl
            _ ≤ A * (x * listProd (y :: rest)) := hfull
            _ = (A * x) * listProd (y :: rest) := by ac_rfl
        rcases ih (A * x) (B * (x - 1)) (List.cons_ne_nil y rest) hAB1
          (fun z hz => hx2 z (List.Mem.tail x hz)) htl_full with ⟨m', hm'1, hm'le, hpref', hfull'⟩
        refine ⟨m' + 1, by omega, by simp; omega, ?_, ?_⟩
        · have hsub : m' + 1 - 1 = (m' - 1) + 1 := by omega
          rw [hsub, List.take_succ_cons, listProd, listProdPred]
          calc A * (x * listProd ((y :: rest).take (m' - 1)))
              = (A * x) * listProd ((y :: rest).take (m' - 1)) := by ac_rfl
            _ < (B * (x - 1)) * listProdPred ((y :: rest).take (m' - 1)) := hpref'
            _ = B * ((x - 1) * listProdPred ((y :: rest).take (m' - 1))) := by ac_rfl
        · rw [List.take_succ_cons, listProd, listProdPred]
          calc B * ((x - 1) * listProdPred ((y :: rest).take m'))
              = (B * (x - 1)) * listProdPred ((y :: rest).take m') := by ac_rfl
            _ ≤ (A * x) * listProd ((y :: rest).take m') := hfull'
            _ = A * (x * listProd ((y :: rest).take m')) := by ac_rfl

/-- **Main Alternating-Process Theorem:**
    Starting from any valid state `(T, D, R)` with `R ≠ []` and `max(stateA, stateB) ≤ 2^(2^t)`
    (where `t = 2 * T.length + D.length`), executing alternating Down-phases and Intermediate
    Up-phases terminates in a Final Up-phase state `(T*, D*, [])` with `s = D*.length ≥ 1`,
    `stateB < stateA < 2^(2^(2*k - s))`, and if `s = 1` then `2 * blockProd N T* ≤ 2^(2^(2*k - 2))`. -/
theorem alternating_to_final_up {N : Nat} (hperf : IsOddPerfect N) :
    ∀ (rem : Nat) (T D R : List Nat),
    ValidState N T D R →
    R ≠ [] →
    rem = 2 * R.length + D.length →
    stateA N T D ≤ 2 ^ (2 ^ (2 * T.length + D.length)) →
    stateB N T D ≤ 2 ^ (2 ^ (2 * T.length + D.length)) →
    ∃ T_f D_f, ValidState N T_f D_f [] ∧
      1 ≤ D_f.length ∧
      stateB N T_f D_f < stateA N T_f D_f ∧
      stateA N T_f D_f < 2 ^ (2 ^ (2 * omega N - D_f.length)) ∧
      (D_f.length = 1 → 2 * blockProd N T_f ≤ 2 ^ (2 ^ (2 * omega N - 2))) := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro T D R hv hR_ne hrem hA_le hB_le
    have hsub := validState_sub hv
    have hnd := validState_nodups hv
    have hlen := validState_len hv
    have hne_AB := state_A_ne_B hperf hv (Or.inr hR_ne)
    have hT_pr : ∀ p ∈ T, IsPrime p := fun p hp => (odd_prime_of_mem_primeFactors hperf (hsub.1 p hp)).1
    have hD_pr : ∀ p ∈ D, IsPrime p := fun p hp => (odd_prime_of_mem_primeFactors hperf (hsub.2.1 p hp)).1
    have hR_pr : ∀ p ∈ R, IsPrime p := fun p hp => (odd_prime_of_mem_primeFactors hperf (hsub.2.2 p hp)).1
    have hA_pos : 1 ≤ stateA N T D := by
      unfold stateA
      exact Nat.mul_pos (sigma_pos (blockProd_pos hT_pr))
        (listProd_pos (fun p hp => by have := (hD_pr p hp).1; omega))
    have hB_pos : 1 ≤ stateB N T D := by
      unfold stateB
      exact Nat.mul_pos (Nat.mul_pos (by decide) (blockProd_pos hT_pr))
        (listProdPred_pos (fun p hp => (hD_pr p hp).1))
    -- Split: Down-phase (stateA < stateB) vs Intermediate Up-phase (stateB < stateA)!
    by_cases hdown : stateA N T D < stateB N T D
    · -- DOWN-PHASE! Sort R increasingly as R_s = sortBy id R!
      let R_s := sortBy id R
      have hRs_ne : R_s ≠ [] := by
        intro h; have h1 : R_s.length = R.length := sortBy_length id R; rw [h] at h1
        cases R with | nil => exact hR_ne rfl | cons _ _ => simp at h1
      have hRs_ge2 : ∀ p ∈ R_s, 2 ≤ p := fun p hp =>
        (hR_pr p ((mem_sortBy_iff id p R).mp hp)).1
      have hRs_inc : Nondecreasing R_s := by
        have h := nondecreasing_map_sortBy id R
        simpa using h
      -- Show stateB * listProdPred R_s < stateA * listProd R_s!
      have hRs_cross : stateB N T D * listProdPred R_s ≤ stateA N T D * listProd R_s := by
        have hrat := state_ratio_eq hperf hv
        -- On R: sigma (blockProd N R) * listProdPred R < blockProd N R * listProd R!
        have hR_prod_lt : sigma (blockProd N R) * listProdPred R < blockProd N R * listProd R := by
          rw [sigma_blockProd hnd.2.2 hR_pr]
          have hgen : ∀ L : List Nat, L ≠ [] → (∀ p ∈ L, IsPrime p) →
              L.foldr (fun p acc => sigmaPow p (vp p N) * acc) 1 * listProdPred L <
              blockProd N L * listProd L := by
            intro L; induction L with
            | nil => intro h; exact absurd rfl h
            | cons p tl ihl =>
              intro _ hL
              have hp := hL p (List.Mem.head tl)
              have h1 := sigmaPow_lt_ratio (e := vp p N) hp.1
              cases tl with
              | nil =>
                simp only [List.foldr, listProdPred, blockProd, listProd, Nat.mul_one]
                exact h1
              | cons q rest =>
                have h2 := ihl (List.cons_ne_nil q rest) (fun x hx => hL x (List.Mem.tail p hx))
                simp only [List.foldr, listProdPred, blockProd, listProd]
                calc (sigmaPow p (vp p N) * (q :: rest).foldr (fun p acc => sigmaPow p (vp p N) * acc) 1) *
                        ((p - 1) * listProdPred (q :: rest))
                    = (sigmaPow p (vp p N) * (p - 1)) *
                        ((q :: rest).foldr (fun p acc => sigmaPow p (vp p N) * acc) 1 * listProdPred (q :: rest)) := by ac_rfl
                  _ < (p ^ vp p N * p) * (blockProd N (q :: rest) * listProd (q :: rest)) :=
                      Nat.mul_lt_mul_of_lt_of_lt h1 h2
                  _ = (p ^ vp p N * blockProd N (q :: rest)) * (p * listProd (q :: rest)) := by ac_rfl
          exact hgen R hR_ne hR_pr
        have hDy_le : listProdPred (D.map (yVal N)) ≤ listProd (D.map (yVal N)) :=
          listProdPred_le_listProd (fun x hx => by
            rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
            unfold yVal; exact Nat.pow_pos (by have := (hD_pr p hp).1; omega))
        have hR_eq1 : listProd R_s = listProd R :=
          listProd_eq_of_nodup_iff (nodup_sortBy id hnd.2.2) hnd.2.2 (fun p => mem_sortBy_iff id p R)
        have hR_eq2 : listProdPred R_s = listProdPred R :=
          listProdPred_eq_of_nodup_iff (nodup_sortBy id hnd.2.2) hnd.2.2 (fun p => mem_sortBy_iff id p R)
        rw [hR_eq1, hR_eq2]
        have hmul :
            (listProd (D.map (yVal N)) * blockProd N R * sigma (blockProd N R)) * (stateB N T D * listProdPred R) <
            (listProd (D.map (yVal N)) * blockProd N R * sigma (blockProd N R)) * (stateA N T D * listProd R) := by
          have hstep1 : (stateB N T D * listProd (D.map (yVal N)) * blockProd N R) *
                (sigma (blockProd N R) * listProdPred R) <
              (stateA N T D * listProdPred (D.map (yVal N)) * sigma (blockProd N R)) *
                (blockProd N R * listProd R) := by
            rw [hrat]
            exact Nat.mul_lt_mul_of_pos_left hR_prod_lt
              (Nat.mul_pos (Nat.mul_pos hA_pos (listProdPred_pos (fun x hx => by
                rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
                unfold yVal; exact Nat.le_trans (hD_pr p hp).1 (Nat.le_self_pow (by omega) p))))
                (sigma_pos (blockProd_pos hR_pr)))
          have hstep2 : (stateA N T D * listProdPred (D.map (yVal N)) * sigma (blockProd N R)) * (blockProd N R * listProd R) ≤
              (stateA N T D * listProd (D.map (yVal N)) * sigma (blockProd N R)) * (blockProd N R * listProd R) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hDy_le))
          calc (listProd (D.map (yVal N)) * blockProd N R * sigma (blockProd N R)) * (stateB N T D * listProdPred R)
              = (stateB N T D * listProd (D.map (yVal N)) * blockProd N R) * (sigma (blockProd N R) * listProdPred R) := by ac_rfl
            _ < (stateA N T D * listProd (D.map (yVal N)) * sigma (blockProd N R)) * (blockProd N R * listProd R) :=
                Nat.lt_of_lt_of_le hstep1 hstep2
            _ = (listProd (D.map (yVal N)) * blockProd N R * sigma (blockProd N R)) * (stateA N T D * listProd R) := by ac_rfl
        exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left hmul)
      -- Find minimal crossing prefix P_add = R_s.take m (1 ≤ m ≤ R_s.length)!
      rcases find_min_crossing R_s (stateA N T D) (stateB N T D) hRs_ne hdown hRs_ge2 hRs_cross with
        ⟨m, hm1, hmle, hpref, hfull⟩
      let P_add := R_s.take m
      let R' := R_s.drop m
      let D' := D ++ P_add
      have hP_len : P_add.length = m := List.length_take_of_le hmle
      have hP_ne : P_add ≠ [] := by intro h; rw [h] at hP_len; simp at hP_len; omega
      have hhv' : ValidState N T D' R' := by
        have hRs_split : P_add ++ R' = R_s := List.take_append_drop m R_s
        have hnd_all : (T ++ D' ++ R').Nodup := by
          have heq : T ++ D' ++ R' = T ++ D ++ R_s := by
            dsimp [D']; rw [List.append_assoc T (D ++ P_add) R',
              List.append_assoc D P_add R', hRs_split, ← List.append_assoc]
          rw [heq]
          have h1 := List.nodup_append.mp hv.nd
          refine List.nodup_append.mpr ⟨h1.1, nodup_sortBy id hnd.2.2, fun a ha b hb => ?_⟩
          exact h1.2.2 a ha b ((mem_sortBy_iff id b R).mp hb)
        refine ⟨hnd_all, fun p => ?_⟩
        have heq : T ++ D' ++ R' = T ++ D ++ R_s := by
          dsimp [D']; rw [List.append_assoc T (D ++ P_add) R',
            List.append_assoc D P_add R', hRs_split, ← List.append_assoc]
        rw [heq]
        dsimp [R_s]
        simp only [List.mem_append, mem_sortBy_iff]
        have := hv.mem_iff p
        simp only [List.mem_append] at this
        exact this
      -- Compute new stateA', stateB' and apply Lemma 1 (`phase_amplification_le_B`)!
      have hA'_eq : stateA N T D' = stateA N T D * listProd P_add := by
        unfold stateA; dsimp [D']; rw [listProd_append]; ac_rfl
      have hB'_eq : stateB N T D' = stateB N T D * listProdPred P_add := by
        unfold stateB; dsimp [D']; rw [listProdPred_append]; ac_rfl
      have hP_inc : Nondecreasing P_add := by
        have hgen : ∀ (L : List Nat) (n : Nat), Nondecreasing L → Nondecreasing (L.take n) := by
          intro L; induction L with
          | nil => intro _ _; simp [Nondecreasing]
          | cons a tl ihl =>
            intro n hL
            cases n with
            | zero => simp [Nondecreasing]
            | succ n' =>
              cases tl with
              | nil => simp [Nondecreasing]
              | cons b rest =>
                cases n' with
                | zero => simp [Nondecreasing]
                | succ n'' =>
                  simp only [List.take_succ_cons]
                  exact ⟨hL.1, ihl (n'' + 1) hL.2⟩
        exact hgen R_s m hRs_inc
      have hP_take : P_add.take (P_add.length - 1) = R_s.take (m - 1) := by
        dsimp [P_add]; rw [hP_len, List.take_take, Nat.min_eq_left (by omega)]
      have hA'_lt : stateA N T D' < 2 ^ (2 ^ (2 * T.length + D'.length)) := by
        have hamp := phase_amplification_le_B hP_ne hA_pos hdown
          (fun p hp => hRs_ge2 p (List.mem_of_mem_take hp)) hP_inc (hP_take ▸ hpref) hfull
        rw [← hA'_eq, hP_len] at hamp
        have hlenD' : D'.length = D.length + m := by dsimp [D']; rw [List.length_append, hP_len]
        have hexp : 2 * T.length + D'.length = (2 * T.length + D.length) + m := by omega
        calc stateA N T D' < (stateB N T D) ^ (2 ^ m) := hamp
          _ ≤ (2 ^ (2 ^ (2 * T.length + D.length))) ^ (2 ^ m) := Nat.pow_le_pow_left hB_le _
          _ = 2 ^ (2 ^ (2 * T.length + D.length) * 2 ^ m) := (Nat.pow_mul 2 _ _).symm
          _ = 2 ^ (2 ^ (2 * T.length + D'.length)) := by rw [← Nat.pow_add, hexp]
      have hB'_le_A' : stateB N T D' ≤ stateA N T D' := by rw [hA'_eq, hB'_eq]; exact hfull
      have hD'_ne : D' ≠ [] := by
        intro h
        have hlen0 : D'.length = 0 := congrArg List.length h
        dsimp [D'] at hlen0
        rw [List.length_append, hP_len] at hlen0
        omega
      have hB'_lt_A' : stateB N T D' < stateA N T D' := by
        have hne := state_A_ne_B hperf hhv' (Or.inl hD'_ne)
        omega
      -- Check if R' = [] (WE REACHED THE FINAL UP-PHASE!!)!
      by_cases hR'_nil : R' = []
      · rw [hR'_nil] at hhv'
        have hD'_len_k : T.length + D'.length = omega N := by
          have := validState_len hhv'; simp at this; exact this
        have hexp_eq : 2 * T.length + D'.length = 2 * omega N - D'.length := by omega
        refine ⟨T, D', hhv', by cases hD'c : D' with | nil => exact absurd hD'c hD'_ne | cons _ _ => simp,
          hB'_lt_A', hexp_eq ▸ hA'_lt, fun hD1 => ?_⟩
        -- If D'.length = 1, then since P_add.length = m ≥ 1 and D' = D ++ P_add, we MUST have D = [] and m = 1!
        have hD_nil : D = [] := by
          have h1 : D.length + m = 1 := by
            have : D'.length = D.length + m := by dsimp [D']; rw [List.length_append, hP_len]
            omega
          cases D with | nil => rfl | cons _ _ => simp at h1; omega
        rw [hD_nil] at hB_le
        have hT_k1 : T.length = omega N - 1 := by omega
        have hexp_prev : 2 * T.length + ([] : List Nat).length = 2 * omega N - 2 := by
          have hk3 := omega_ge_three hperf; simp; omega
        rw [hexp_prev] at hB_le
        unfold stateB at hB_le; simp only [listProdPred, Nat.mul_one] at hB_le
        exact hB_le
      · -- R' ≠ []: recurse with rem' = 2 * R'.length + D'.length < rem!
        have hR'_len : R'.length = R.length - m := by
          dsimp [R']; rw [List.length_drop, sortBy_length]
        have hD'_len : D'.length = D.length + m := by dsimp [D']; rw [List.length_append, hP_len]
        have hm_le_R : m ≤ R.length := by rwa [sortBy_length] at hmle
        have hrem_lt : 2 * R'.length + D'.length < rem := by omega
        exact ih (2 * R'.length + D'.length) hrem_lt T D' R' hhv' hR'_nil rfl
          (Nat.le_of_lt hA'_lt) (Nat.le_of_lt (Nat.lt_trans hB'_lt_A' hA'_lt))
    · -- INTERMEDIATE UP-PHASE (stateB < stateA, R ≠ [])!
      have hup : stateB N T D < stateA N T D := by omega
      -- Must have D ≠ [] (if D = [], then stateA < stateB since blockProd R < sigma (blockProd R))!
      have hD_ne : D ≠ [] := by
        intro hD_nil
        have hrat := state_ratio_eq hperf hv
        rw [hD_nil] at hrat; simp only [List.map_nil, listProd, listProdPred, Nat.mul_one] at hrat
        have hR_gt1 : 1 < blockProd N R := by
          cases hRc : R with
          | nil => exact absurd hRc hR_ne
          | cons r tl =>
            simp only [blockProd]
            have hr_mem := hsub.2.2 r (by rw [hRc]; exact List.Mem.head tl)
            have ⟨hrp, _, hr3⟩ := odd_prime_of_mem_primeFactors hperf hr_mem
            have hvr := vp_pos_of_dvd hrp hperf.1 ((mem_primeFactors_iff hperf.1).mp hr_mem).2
            have hpow : 3 ≤ r ^ vp r N := Nat.le_trans hr3 (Nat.le_self_pow (by omega) r)
            have htl : 1 ≤ blockProd N tl := blockProd_pos (fun p hp => hR_pr p (by rw [hRc]; exact List.Mem.tail r hp))
            have := Nat.mul_le_mul hpow htl
            omega
        have hmul : stateA N T [] * blockProd N R < stateA N T [] * sigma (blockProd N R) :=
          Nat.mul_lt_mul_of_pos_left (sigma_gt_self hR_gt1) (hD_nil ▸ hA_pos)
        have hmul2 : stateB N T [] * blockProd N R < stateA N T [] * blockProd N R :=
          Nat.mul_lt_mul_of_pos_right (hD_nil ▸ hup) (blockProd_pos hR_pr)
        omega
      -- Sort D by increasing yVal N: D_s = sortBy (yVal N) D!
      let D_s := sortBy (yVal N) D
      let ys := D_s.map (yVal N)
      have hDs_ne : D_s ≠ [] := by
        intro h; have h1 : D_s.length = D.length := sortBy_length (yVal N) D; rw [h] at h1
        cases D with | nil => exact hD_ne rfl | cons _ _ => simp at h1
      have hys_ne : ys ≠ [] := by
        intro h; cases hDsc : D_s with | nil => exact hDs_ne hDsc | cons _ _ => simp [ys, hDsc] at h
      have hys_ge2 : ∀ y ∈ ys, 2 ≤ y := by
        intro y hy; rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩
        have hp' := hD_pr p ((mem_sortBy_iff (yVal N) p D).mp hp)
        unfold yVal; exact Nat.le_trans hp'.1 (Nat.le_self_pow (by omega) p)
      have hys_inc : Nondecreasing ys := nondecreasing_map_sortBy (yVal N) D
      -- Show stateA * listProdPred ys < stateB * listProd ys (from state_ratio_eq + blockProd R < sigma R)!
      have hys_cross : stateA N T D * listProdPred ys ≤ stateB N T D * listProd ys := by
        have hrat := state_ratio_eq hperf hv
        have hR_gt1 : 1 < blockProd N R := by
          cases hRc : R with
          | nil => exact absurd hRc hR_ne
          | cons r tl =>
            simp only [blockProd]
            have hr_mem := hsub.2.2 r (by rw [hRc]; exact List.Mem.head tl)
            have ⟨hrp, _, hr3⟩ := odd_prime_of_mem_primeFactors hperf hr_mem
            have hvr := vp_pos_of_dvd hrp hperf.1 ((mem_primeFactors_iff hperf.1).mp hr_mem).2
            have hpow : 3 ≤ r ^ vp r N := Nat.le_trans hr3 (Nat.le_self_pow (by omega) r)
            have htl : 1 ≤ blockProd N tl := blockProd_pos (fun p hp => hR_pr p (by rw [hRc]; exact List.Mem.tail r hp))
            have := Nat.mul_le_mul hpow htl
            omega
        have hsig_gt := sigma_gt_self hR_gt1
        have heq1 : listProd ys = listProd (D.map (yVal N)) :=
          listProd_map_eq_of_nodup_iff (yVal N) (nodup_sortBy (yVal N) hnd.2.1) hnd.2.1
            (fun p => mem_sortBy_iff (yVal N) p D)
        have heq2 : listProdPred ys = listProdPred (D.map (yVal N)) :=
          listProdPred_map_eq_of_nodup_iff (yVal N) (nodup_sortBy (yVal N) hnd.2.1) hnd.2.1
            (fun p => mem_sortBy_iff (yVal N) p D)
        rw [heq1, heq2]
        have hmul : (stateA N T D * listProdPred (D.map (yVal N))) * blockProd N R <
            (stateB N T D * listProd (D.map (yVal N))) * blockProd N R := by
          rw [hrat]
          exact Nat.mul_lt_mul_of_pos_left hsig_gt
            (Nat.mul_pos hA_pos (listProdPred_pos (fun x hx => by
              rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
              unfold yVal; exact Nat.le_trans (hD_pr p hp).1 (Nat.le_self_pow (by omega) p))))
        exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_right hmul)
      -- Find minimal crossing prefix of length m (1 ≤ m ≤ ys.length)!
      rcases find_min_crossing ys (stateB N T D) (stateA N T D) hys_ne hup hys_ge2 hys_cross with
        ⟨m, hm1, hmle, hpref, hfull⟩
      let P_fix := D_s.take m
      let D' := D_s.drop m
      let T' := T ++ P_fix
      have hP_len : P_fix.length = m := List.length_take_of_le (by rwa [List.length_map] at hmle)
      have hys_take : ys.take m = P_fix.map (yVal N) := (List.map_take).symm
      have hhv' : ValidState N T' D' R := by
        have hDs_split : P_fix ++ D' = D_s := List.take_append_drop m D_s
        have heq : T' ++ D' ++ R = T ++ D_s ++ R := by
          dsimp [T']; rw [List.append_assoc T P_fix D', hDs_split]
        have hnd_all : (T' ++ D' ++ R).Nodup := by
          rw [heq]
          have h1 := List.nodup_append.mp hv.nd
          have h2 := List.nodup_append.mp h1.1
          have hnd_TDs : (T ++ D_s).Nodup := List.nodup_append.mpr
            ⟨h2.1, nodup_sortBy (yVal N) hnd.2.1, fun a ha b hb => h2.2.2 a ha b ((mem_sortBy_iff (yVal N) b D).mp hb)⟩
          refine List.nodup_append.mpr ⟨hnd_TDs, h1.2.1, fun a ha b hb => ?_⟩
          apply h1.2.2 a _ b hb
          rcases List.mem_append.mp ha with h | h
          · exact List.mem_append_left D h
          · exact List.mem_append_right T ((mem_sortBy_iff (yVal N) a D).mp h)
        refine ⟨hnd_all, fun p => ?_⟩
        rw [heq]; dsimp [D_s]; simp only [List.mem_append, mem_sortBy_iff]
        have := hv.mem_iff p; simp only [List.mem_append] at this; exact this
      -- Exact divisibility relation between (stateA', stateB') and (stateA, stateB):
      --   stateA' * (listProd P_fix * listProdPred P_fix) = stateA * listProdPred (P_fix.map (yVal N))
      --   stateB' * (listProd P_fix * listProdPred P_fix) = stateB * listProd (P_fix.map (yVal N))
      have hP_pr : ∀ p ∈ P_fix, IsPrime p := fun p hp =>
        hD_pr p ((mem_sortBy_iff (yVal N) p D).mp (List.mem_of_mem_take hp))
      have hDs_nd : D_s.Nodup := nodup_sortBy (yVal N) hnd.2.1
      have hP_nd : P_fix.Nodup := (List.nodup_append.mp (by rw [List.take_append_drop]; exact hDs_nd)).1
      have hA'_rel : stateA N T' D' * (listProd P_fix * listProdPred P_fix) =
          stateA N T D * listProdPred (P_fix.map (yVal N)) := by
        have hcop_TP : Nat.gcd (blockProd N T) (blockProd N P_fix) = 1 := by
          have h1 := List.nodup_append.mp (validState_nodups hhv').1
          exact coprime_blockProd_disjoint hT_pr hP_pr (fun a ha b => h1.2.2 a ha a b rfl)
        have hD_prod : listProd D = listProd P_fix * listProd D' := by
          have h1 : listProd D = listProd D_s :=
            listProd_eq_of_nodup_iff hnd.2.1 (nodup_sortBy (yVal N) hnd.2.1) (fun p => (mem_sortBy_iff (yVal N) p D).symm)
          rw [h1, ← List.take_append_drop m D_s, listProd_append]
        have hP_sig : listProdPred P_fix * sigma (blockProd N P_fix) = listProdPred (P_fix.map (yVal N)) := by
          rw [sigma_blockProd hP_nd hP_pr]
          have hgen : ∀ L : List Nat, (∀ p ∈ L, 2 ≤ p) →
              listProdPred L * L.foldr (fun p acc => sigmaPow p (vp p N) * acc) 1 =
              listProdPred (L.map (yVal N)) := by
            intro L hL; induction L with
            | nil => simp [listProdPred]
            | cons p tl ihl =>
              have hp2 := hL p (List.Mem.head tl)
              have h1 := sigmaPow_mul_pred p (vp p N) (by omega)
              have hsub : (p - 1) * sigmaPow p (vp p N) = yVal N p - 1 := by unfold yVal; omega
              simp only [List.map_cons, listProdPred, List.foldr]
              calc ((p - 1) * listProdPred tl) * (sigmaPow p (vp p N) * tl.foldr (fun p acc => sigmaPow p (vp p N) * acc) 1)
                  = ((p - 1) * sigmaPow p (vp p N)) *
                      (listProdPred tl * tl.foldr (fun p acc => sigmaPow p (vp p N) * acc) 1) := by ac_rfl
                _ = (yVal N p - 1) * listProdPred (tl.map (yVal N)) := by rw [hsub, ihl (fun x hx => hL x (List.Mem.tail p hx))]
          exact hgen P_fix (fun p hp => (hP_pr p hp).1)
        unfold stateA; dsimp [T']
        rw [blockProd_append, sigma_mul_coprime (blockProd_pos hT_pr) (blockProd_pos hP_pr) hcop_TP, hD_prod]
        calc (sigma (blockProd N T) * sigma (blockProd N P_fix) * listProd D') * (listProd P_fix * listProdPred P_fix)
            = (sigma (blockProd N T) * (listProd P_fix * listProd D')) * (listProdPred P_fix * sigma (blockProd N P_fix)) := by ac_rfl
          _ = (sigma (blockProd N T) * (listProd P_fix * listProd D')) * listProdPred (P_fix.map (yVal N)) := by rw [hP_sig]
      have hB'_rel : stateB N T' D' * (listProd P_fix * listProdPred P_fix) =
          stateB N T D * listProd (P_fix.map (yVal N)) := by
        have hD_pred : listProdPred D = listProdPred P_fix * listProdPred D' := by
          have h1 : listProdPred D = listProdPred D_s :=
            listProdPred_eq_of_nodup_iff hnd.2.1 (nodup_sortBy (yVal N) hnd.2.1) (fun p => (mem_sortBy_iff (yVal N) p D).symm)
          rw [h1, ← List.take_append_drop m D_s, listProdPred_append]
        have hP_y : listProd P_fix * blockProd N P_fix = listProd (P_fix.map (yVal N)) := by
          have hgen : ∀ L : List Nat, listProd L * blockProd N L = listProd (L.map (yVal N)) := by
            intro L; induction L with
            | nil => simp [listProd, blockProd]
            | cons p tl ihl =>
              simp only [List.map_cons, listProd, blockProd]
              calc (p * listProd tl) * (p ^ vp p N * blockProd N tl)
                  = (p ^ vp p N * p) * (listProd tl * blockProd N tl) := by ac_rfl
                _ = yVal N p * listProd (tl.map (yVal N)) := by rw [← yVal_eq_mul, ihl]
          exact hgen P_fix
        unfold stateB; dsimp [T']
        rw [blockProd_append, hD_pred]
        calc (2 * (blockProd N T * blockProd N P_fix) * listProdPred D') * (listProd P_fix * listProdPred P_fix)
            = (2 * blockProd N T * (listProdPred P_fix * listProdPred D')) * (listProd P_fix * blockProd N P_fix) := by ac_rfl
          _ = (2 * blockProd N T * (listProdPred P_fix * listProdPred D')) * listProd (P_fix.map (yVal N)) := by rw [hP_y]
      -- Apply Lemma 1 (`phase_amplification_le_B`) to `ys.take m`!
      have hys_m_len : (ys.take m).length = m := List.length_take_of_le hmle
      have hys_m_ne : ys.take m ≠ [] := by intro h; rw [h] at hys_m_len; simp at hys_m_len; omega
      have hys_m_inc : Nondecreasing (ys.take m) := by
        have hgen : ∀ (L : List Nat) (n : Nat), Nondecreasing L → Nondecreasing (L.take n) := by
          intro L; induction L with
          | nil => intro _ _; simp [Nondecreasing]
          | cons a tl ihl =>
            intro n hL; cases n with
            | zero => simp [Nondecreasing]
            | succ n' => cases tl with
              | nil => simp [Nondecreasing]
              | cons b rest => cases n' with
                | zero => simp [Nondecreasing]
                | succ n'' => simp only [List.take_succ_cons]; exact ⟨hL.1, ihl (n'' + 1) hL.2⟩
        exact hgen ys m hys_inc
      have hys_m_take : (ys.take m).take ((ys.take m).length - 1) = ys.take (m - 1) := by
        rw [hys_m_len, List.take_take, Nat.min_eq_left (by omega)]
      have hamp := phase_amplification_le_B hys_m_ne hB_pos hup
        (fun y hy => hys_ge2 y (List.mem_of_mem_take hy)) hys_m_inc (hys_m_take ▸ hpref) hfull
      rw [hys_m_len, hys_take] at hamp
      have hfac_ge1 : 1 ≤ listProd P_fix * listProdPred P_fix :=
        Nat.mul_pos (listProd_pos (fun p hp => by have := (hP_pr p hp).1; omega))
          (listProdPred_pos (fun p hp => (hP_pr p hp).1))
      have hT'_len : T'.length = T.length + m := by dsimp [T']; rw [List.length_append, hP_len]
      have hD'_len : D'.length = D.length - m := by dsimp [D']; rw [List.length_drop, sortBy_length]
      have hm_le_D : m ≤ D.length := by rw [List.length_map, sortBy_length] at hmle; exact hmle
      have hexp_t' : 2 * T'.length + D'.length = (2 * T.length + D.length) + m := by omega
      have hB'_lt : stateB N T' D' < 2 ^ (2 ^ (2 * T'.length + D'.length)) := by
        have h1 : stateB N T' D' ≤ stateB N T D * listProd (P_fix.map (yVal N)) := by
          rw [← hB'_rel]; exact Nat.le_mul_of_pos_right _ hfac_ge1
        calc stateB N T' D' ≤ stateB N T D * listProd (P_fix.map (yVal N)) := h1
          _ < (stateA N T D) ^ (2 ^ m) := hamp
          _ ≤ (2 ^ (2 ^ (2 * T.length + D.length))) ^ (2 ^ m) := Nat.pow_le_pow_left hA_le _
          _ = 2 ^ (2 ^ (2 * T.length + D.length) * 2 ^ m) := (Nat.pow_mul 2 _ _).symm
          _ = 2 ^ (2 ^ (2 * T'.length + D'.length)) := by rw [← Nat.pow_add, hexp_t']
      have hA'_le_B' : stateA N T' D' ≤ stateB N T' D' := by
        have hmul : stateA N T' D' * (listProd P_fix * listProdPred P_fix) ≤
            stateB N T' D' * (listProd P_fix * listProdPred P_fix) := by
          rw [hA'_rel, hB'_rel, ← hys_take]; exact hfull
        exact Nat.le_of_mul_le_mul_right hmul hfac_ge1
      have hrem_lt : 2 * R.length + D'.length < rem := by omega
      exact ih (2 * R.length + D'.length) hrem_lt T' D' R hhv' hR_ne rfl
        (Nat.le_trans hA'_le_B' (Nat.le_of_lt hB'_lt)) (Nat.le_of_lt hB'_lt)

/-! =========================================================================
    SECTION 4: FINAL UP-PHASE ANALYSIS (`s = 1`, `s = 2`, `s ≥ 3`) & MAIN THEOREM
    ========================================================================= -/

/-- Unimodal induction for the prefix `ys_pref` of length `r = s - 2` in the Final Up-phase (`s ≥ 3`):
    tracks `A_i = A_* * listProdPred (ys_pref.take i)`, `B_i = B_* * listProd (ys_pref.take i)`,
    `d_i = A_i - B_i ≥ 1`.
    Proves for all `0 ≤ i ≤ r - 1` (i.e. `s - 3` steps):
      `A_i ^ 2 ≤ A_* ^ (2 * 2^i) * d_i`. -/
theorem final_up_mid_ind : ∀ (i : Nat) (A₀ B₀ s : Nat) (ys_all : List Nat),
    ys_all.length = s →
    i + 3 ≤ s →
    1 ≤ B₀ →
    B₀ < A₀ →
    s + 2 ≤ A₀ →
    (∀ y ∈ ys_all, 2 ≤ y) →
    Nondecreasing ys_all →
    A₀ * listProdPred ys_all = B₀ * listProd ys_all →
    let A_i := A₀ * listProdPred (ys_all.take i)
    let B_i := B₀ * listProd (ys_all.take i)
    B_i < A_i ∧ A₀ ≤ A_i ∧ A_i ^ 2 ≤ A₀ ^ (2 * 2 ^ i) * (A_i - B_i) := by
  intro i
  induction i with
  | zero =>
    intro A₀ B₀ s ys_all _ _ _ hBA _ _ _ _
    simp only [List.take_zero, listProd, listProdPred, Nat.mul_one, Nat.pow_zero, Nat.mul_one]
    refine ⟨hBA, Nat.le_refl A₀, ?_⟩
    exact Nat.le_mul_of_pos_right (A₀ ^ 2) (by omega)
  | succ i ih =>
    intro A₀ B₀ s ys_all hlen his hB₀ hBA hAs hy2 hinc heq
    have ⟨hBi_lt, hAi_ge, hAi_sq⟩ := ih A₀ B₀ s ys_all hlen (by omega) hB₀ hBA hAs hy2 hinc heq
    let A_i := A₀ * listProdPred (ys_all.take i)
    let B_i := B₀ * listProd (ys_all.take i)
    let d_i := A_i - B_i
    have hys_lt : i < ys_all.length := by omega
    let y := ys_all[i]'hys_lt
    have hy_ge2 : 2 ≤ y := hy2 y (List.getElem_mem hys_lt)
    have htake_succ : ys_all.take (i + 1) = ys_all.take i ++ [y] := List.take_succ_eq_append_getElem hys_lt
    let A_n := A₀ * listProdPred (ys_all.take (i + 1))
    let B_n := B₀ * listProd (ys_all.take (i + 1))
    have hAn_eq : A_n = A_i * (y - 1) := by
      dsimp [A_n, A_i]; rw [htake_succ, listProdPred_append, listProdPred, listProdPred, Nat.mul_one]; ac_rfl
    have hBn_eq : B_n = B_i * y := by
      dsimp [B_n, B_i]; rw [htake_succ, listProd_append, listProd, listProd, Nat.mul_one]; ac_rfl
    -- Show B_n < A_n (since ys_all.drop (i + 1) is nonempty!):
    have hBn_lt : B_n < A_n := by
      have hsplit := List.take_append_drop (i + 1) ys_all
      have hdrop_ne : ys_all.drop (i + 1) ≠ [] := by
        intro h; have h1 : (ys_all.drop (i + 1)).length = 0 := by rw [h]; rfl
        rw [List.length_drop, hlen] at h1; omega
      have hdrop_lt := listProdPred_lt_listProd hdrop_ne (fun z hz => hy2 z (List.mem_of_mem_drop hz))
      have hmul : A_n * listProdPred (ys_all.drop (i + 1)) = B_n * listProd (ys_all.drop (i + 1)) := by
        dsimp [A_n, B_n]
        rw [Nat.mul_assoc, ← listProdPred_append, hsplit, Nat.mul_assoc, ← listProd_append, hsplit]
        exact heq
      have hAn_pos : 0 < A_n := by
        rw [hAn_eq]; exact Nat.mul_pos (by omega) (by omega)
      have hlt : B_n * listProd (ys_all.drop (i + 1)) < A_n * listProd (ys_all.drop (i + 1)) := by
        rw [← hmul]; exact Nat.mul_lt_mul_of_pos_left hdrop_lt hAn_pos
      exact Nat.lt_of_mul_lt_mul_right hlt
    -- Show A_i * (y - 1)^(s - i) ≤ B_i * y^(s - i) (from nondecreasing `ys_all.drop i`!):
    have hpow_m : A_i * (y - 1) ^ (s - i) ≤ B_i * y ^ (s - i) := by
      have hsplit := List.take_append_drop i ys_all
      have hmul : A_i * listProdPred (ys_all.drop i) = B_i * listProd (ys_all.drop i) := by
        dsimp [A_i, B_i]
        rw [Nat.mul_assoc, ← listProdPred_append, hsplit, Nat.mul_assoc, ← listProd_append, hsplit]
        exact heq
      have hdrop_len : (ys_all.drop i).length = s - i := by rw [List.length_drop, hlen]
      have hdrop_ge_y : ∀ z ∈ ys_all.drop i, y ≤ z := by
        have hdrop_inc := nondecreasing_drop hinc i
        have hdrop_cons : ys_all.drop i = y :: ys_all.drop (i + 1) := List.drop_eq_getElem_cons hys_lt
        rw [hdrop_cons] at hdrop_inc ⊢
        have hgen : ∀ (a : Nat) (tl : List Nat), Nondecreasing (a :: tl) → ∀ z ∈ a :: tl, a ≤ z := by
          intro a tl; induction tl generalizing a with
          | nil => intro _ z hz; simp at hz; omega
          | cons b rest ihr =>
            intro h z hz
            cases hz with
            | head => exact Nat.le_refl a
            | tail _ hzt => exact Nat.le_trans h.1 (ihr b h.2 z hzt)
        exact hgen y (ys_all.drop (i + 1)) hdrop_inc
      have hratio_drop : ∀ L : List Nat, (∀ z ∈ L, y ≤ z) →
          (y - 1) ^ L.length * listProd L ≤ y ^ L.length * listProdPred L := by
        intro L; induction L with
        | nil => intro _; simp [listProd, listProdPred]
        | cons z rest ihr =>
          intro hL
          have hz := hL z (List.Mem.head rest)
          have h1 := ratio_mono hy_ge2 hz
          have h2 := ihr (fun w hw => hL w (List.Mem.tail z hw))
          simp only [List.length_cons, Nat.pow_succ, listProd, listProdPred]
          calc (y - 1) ^ rest.length * (y - 1) * (z * listProd rest)
              = (z * (y - 1)) * ((y - 1) ^ rest.length * listProd rest) := by ac_rfl
            _ ≤ (y * (z - 1)) * (y ^ rest.length * listProdPred rest) := Nat.mul_le_mul h1 h2
            _ = y ^ rest.length * y * ((z - 1) * listProdPred rest) := by ac_rfl
      have hr := hratio_drop (ys_all.drop i) hdrop_ge_y
      rw [hdrop_len] at hr
      have hstep : listProd (ys_all.drop i) * (A_i * (y - 1) ^ (s - i)) ≤
          listProd (ys_all.drop i) * (B_i * y ^ (s - i)) := by
        calc listProd (ys_all.drop i) * (A_i * (y - 1) ^ (s - i))
            = A_i * ((y - 1) ^ (s - i) * listProd (ys_all.drop i)) := by ac_rfl
          _ ≤ A_i * (y ^ (s - i) * listProdPred (ys_all.drop i)) := Nat.mul_le_mul_left A_i hr
          _ = y ^ (s - i) * (A_i * listProdPred (ys_all.drop i)) := by ac_rfl
          _ = y ^ (s - i) * (B_i * listProd (ys_all.drop i)) := by rw [hmul]
          _ = listProd (ys_all.drop i) * (B_i * y ^ (s - i)) := by ac_rfl
      exact Nat.le_of_mul_le_mul_left hstep (listProd_pos (fun z hz => by have := hy2 z (List.mem_of_mem_drop hz); omega))
    -- Apply up_step_d_bound: d_n = d_i * (y - 1) - B_i < (s - i) * A_i!
    have hBi_pos : 1 ≤ B_i := Nat.mul_pos hB₀ (listProd_pos (fun z hz => by have := hy2 z (List.mem_of_mem_take hz); omega))
    have hdy_lt : d_i * (y - 1) < (s - i) * A_i :=
      up_step_d_bound hBi_pos hBi_lt (by omega : 1 ≤ s - i) hy_ge2 hpow_m
    let d_n := A_n - B_n
    have hdn_id : B_i + d_n = d_i * (y - 1) := by
      have h1 : A_n = B_n + d_n := (Nat.add_sub_cancel' (by omega)).symm
      have h2 : d_i * (y - 1) + B_i * (y - 1) = A_i * (y - 1) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have h3 : B_i * (y - 1) + B_i = B_i * y := by
        calc B_i * (y - 1) + B_i = B_i * ((y - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ = B_i * y := by rw [Nat.sub_add_cancel (by omega)]
      omega
    have hdn_le : d_n ≤ (s - i) * A_i := by omega
    have hunim := unimodal_half (by omega : B_i + 1 ≤ A_i) (by omega : 1 ≤ d_n) hdn_le (by omega : (s - i) + 2 ≤ A_i)
    -- Combine: d_i^2 * A_n^2 = A_i^2 * (B_i + d_n)^2 ≤ A_i^4 * d_n ≤ (A₀^(2*2^i) * d_i)^2 * d_n!
    have hAn_sq : A_n ^ 2 ≤ A₀ ^ (2 * 2 ^ (i + 1)) * d_n := by
      have hmul_eq : d_i * A_n = A_i * (B_i + d_n) := by rw [hAn_eq, hdn_id]; ac_rfl
      have hsq : d_i ^ 2 * A_n ^ 2 ≤ d_i ^ 2 * (A₀ ^ (2 * 2 ^ (i + 1)) * d_n) := by
        have hAi4 : (A_i ^ 2) ^ 2 ≤ (A₀ ^ (2 * 2 ^ i) * d_i) ^ 2 := Nat.pow_le_pow_left hAi_sq 2
        rw [Nat.mul_pow (A₀ ^ (2 * 2 ^ i)) d_i 2, ← Nat.pow_mul A₀ (2 * 2 ^ i) 2] at hAi4
        have hexp : 2 * 2 ^ i * 2 = 2 * 2 ^ (i + 1) := by rw [Nat.pow_succ]; omega
        rw [hexp] at hAi4
        calc d_i ^ 2 * A_n ^ 2 = (d_i * A_n) ^ 2 := (Nat.mul_pow d_i A_n 2).symm
          _ = (A_i * (B_i + d_n)) ^ 2 := by rw [hmul_eq]
          _ = A_i ^ 2 * (B_i + d_n) ^ 2 := Nat.mul_pow A_i (B_i + d_n) 2
          _ ≤ A_i ^ 2 * (A_i ^ 2 * d_n) := Nat.mul_le_mul_left _ hunim
          _ = (A_i ^ 2) ^ 2 * d_n := by rw [Nat.pow_two (A_i ^ 2)]; ac_rfl
          _ ≤ (A₀ ^ (2 * 2 ^ (i + 1)) * d_i ^ 2) * d_n := Nat.mul_le_mul_right d_n hAi4
          _ = d_i ^ 2 * (A₀ ^ (2 * 2 ^ (i + 1)) * d_n) := by ac_rfl
      exact Nat.le_of_mul_le_mul_left hsq (Nat.pow_pos (by omega))
    refine ⟨hBn_lt, ?_, hAn_sq⟩
    calc A₀ ≤ A_i := hAi_ge
      _ ≤ A_i * (y - 1) := Nat.le_mul_of_pos_right A_i (by omega)
      _ = A_n := hAn_eq.symm

/-- Final-step bounds at `s ≥ 3` (step `s - 3 → s - 2` with `m = 3`, `A_* ≥ 105`):
    for `A_f = A_* * listProdPred (ys_all.take (s - 2))`, `B_f = B_* * listProd (ys_all.take (s - 2))`,
    `d_f = A_f - B_f ≥ 1`:
      (a) `A_f^7 ≤ A_*^(7 * 2^(s - 2)) * d_f^2`  (hence also `≤ A_*^(7 * 2^(s - 2)) * d_f^3`),
      (b) `A_f < 4 * A_*^(2^(s - 2))`,
      (c) `d_f * y_{s - 1} < 2 * A_f`. -/
theorem final_up_last_step {A₀ B₀ s : Nat} {ys_all : List Nat}
    (hlen : ys_all.length = s) (hs : 3 ≤ s)
    (hB₀ : 1 ≤ B₀) (hBA : B₀ < A₀) (hAs : s + 2 ≤ A₀) (hA105 : 105 ≤ A₀)
    (hy2 : ∀ y ∈ ys_all, 2 ≤ y) (hinc : Nondecreasing ys_all)
    (heq : A₀ * listProdPred ys_all = B₀ * listProd ys_all) :
    let A_f := A₀ * listProdPred (ys_all.take (s - 2))
    let B_f := B₀ * listProd (ys_all.take (s - 2))
    let d_f := A_f - B_f
    B_f < A_f ∧
    A_f ^ 7 ≤ A₀ ^ (7 * 2 ^ (s - 2)) * d_f ^ 2 ∧
    A_f ^ 7 ≤ A₀ ^ (7 * 2 ^ (s - 2)) * d_f ^ 3 ∧
    A_f < 4 * A₀ ^ (2 ^ (s - 2)) ∧
    d_f * (ys_all[s - 2]'(by omega)) < 2 * A_f := by
  let i := s - 3
  have hi3 : i + 3 ≤ s := by omega
  have ⟨hBi_lt, hAi_ge, hAi_sq⟩ := final_up_mid_ind i A₀ B₀ s ys_all hlen hi3 hB₀ hBA hAs hy2 hinc heq
  let A_i := A₀ * listProdPred (ys_all.take i)
  let B_i := B₀ * listProd (ys_all.take i)
  let d_i := A_i - B_i
  have hys_lt : i < ys_all.length := by omega
  let y := ys_all[i]'hys_lt
  have hy_ge2 : 2 ≤ y := hy2 y (List.getElem_mem hys_lt)
  have hi1 : i + 1 = s - 2 := by omega
  have htake_succ : ys_all.take (s - 2) = ys_all.take i ++ [y] := by
    rw [← hi1]; exact List.take_succ_eq_append_getElem hys_lt
  let A_f := A₀ * listProdPred (ys_all.take (s - 2))
  let B_f := B₀ * listProd (ys_all.take (s - 2))
  let d_f := A_f - B_f
  have hAf_eq : A_f = A_i * (y - 1) := by
    dsimp [A_f, A_i]; rw [htake_succ, listProdPred_append, listProdPred, listProdPred, Nat.mul_one]; ac_rfl
  have hBf_eq : B_f = B_i * y := by
    dsimp [B_f, B_i]; rw [htake_succ, listProd_append, listProd, listProd, Nat.mul_one]; ac_rfl
  -- Show B_f < A_f:
  have hBf_lt : B_f < A_f := by
    have hsplit := List.take_append_drop (s - 2) ys_all
    have hdrop_ne : ys_all.drop (s - 2) ≠ [] := by
      intro h; have h1 : (ys_all.drop (s - 2)).length = 0 := by rw [h]; rfl
      rw [List.length_drop, hlen] at h1; omega
    have hdrop_lt := listProdPred_lt_listProd hdrop_ne (fun z hz => hy2 z (List.mem_of_mem_drop hz))
    have hmul : A_f * listProdPred (ys_all.drop (s - 2)) = B_f * listProd (ys_all.drop (s - 2)) := by
      dsimp [A_f, B_f]
      rw [Nat.mul_assoc, ← listProdPred_append, hsplit, Nat.mul_assoc, ← listProd_append, hsplit]
      exact heq
    have hlt : B_f * listProd (ys_all.drop (s - 2)) < A_f * listProd (ys_all.drop (s - 2)) := by
      rw [← hmul]; exact Nat.mul_lt_mul_of_pos_left hdrop_lt (by rw [hAf_eq]; exact Nat.mul_pos (by omega) (by omega))
    exact Nat.lt_of_mul_lt_mul_right hlt
  -- Show A_i * (y - 1)^3 ≤ B_i * y^3:
  have hpow3 : A_i * (y - 1) ^ 3 ≤ B_i * y ^ 3 := by
    have hsplit := List.take_append_drop i ys_all
    have hmul : A_i * listProdPred (ys_all.drop i) = B_i * listProd (ys_all.drop i) := by
      dsimp [A_i, B_i]
      rw [Nat.mul_assoc, ← listProdPred_append, hsplit, Nat.mul_assoc, ← listProd_append, hsplit]
      exact heq
    have hdrop_len : (ys_all.drop i).length = 3 := by rw [List.length_drop, hlen]; omega
    have hdrop_ge_y : ∀ z ∈ ys_all.drop i, y ≤ z := by
      have hdrop_inc := nondecreasing_drop hinc i
      have hdrop_cons : ys_all.drop i = y :: ys_all.drop (i + 1) := List.drop_eq_getElem_cons hys_lt
      rw [hdrop_cons] at hdrop_inc ⊢
      have hgen : ∀ (a : Nat) (tl : List Nat), Nondecreasing (a :: tl) → ∀ z ∈ a :: tl, a ≤ z := by
        intro a tl; induction tl generalizing a with
        | nil => intro _ z hz; simp at hz; omega
        | cons b rest ihr =>
          intro h z hz; cases hz with | head => exact Nat.le_refl a | tail _ hzt => exact Nat.le_trans h.1 (ihr b h.2 z hzt)
      exact hgen y (ys_all.drop (i + 1)) hdrop_inc
    have hratio_drop : ∀ L : List Nat, (∀ z ∈ L, y ≤ z) →
        (y - 1) ^ L.length * listProd L ≤ y ^ L.length * listProdPred L := by
      intro L; induction L with
      | nil => intro _; simp [listProd, listProdPred]
      | cons z rest ihr =>
        intro hL
        have h1 := ratio_mono hy_ge2 (hL z (List.Mem.head rest))
        have h2 := ihr (fun w hw => hL w (List.Mem.tail z hw))
        simp only [List.length_cons, Nat.pow_succ, listProd, listProdPred]
        calc (y - 1) ^ rest.length * (y - 1) * (z * listProd rest)
            = (z * (y - 1)) * ((y - 1) ^ rest.length * listProd rest) := by ac_rfl
          _ ≤ (y * (z - 1)) * (y ^ rest.length * listProdPred rest) := Nat.mul_le_mul h1 h2
          _ = y ^ rest.length * y * ((z - 1) * listProdPred rest) := by ac_rfl
    have hr := hratio_drop (ys_all.drop i) hdrop_ge_y
    rw [hdrop_len] at hr
    have hstep : listProd (ys_all.drop i) * (A_i * (y - 1) ^ 3) ≤ listProd (ys_all.drop i) * (B_i * y ^ 3) := by
      calc listProd (ys_all.drop i) * (A_i * (y - 1) ^ 3)
          = A_i * ((y - 1) ^ 3 * listProd (ys_all.drop i)) := by ac_rfl
        _ ≤ A_i * (y ^ 3 * listProdPred (ys_all.drop i)) := Nat.mul_le_mul_left A_i hr
        _ = y ^ 3 * (A_i * listProdPred (ys_all.drop i)) := by ac_rfl
        _ = y ^ 3 * (B_i * listProd (ys_all.drop i)) := by rw [hmul]
        _ = listProd (ys_all.drop i) * (B_i * y ^ 3) := by ac_rfl
    exact Nat.le_of_mul_le_mul_left hstep (listProd_pos (fun z hz => by have := hy2 z (List.mem_of_mem_drop hz); omega))
  have hBi_pos : 1 ≤ B_i := Nat.mul_pos hB₀ (listProd_pos (fun z hz => by have := hy2 z (List.mem_of_mem_take hz); omega))
  have hdy_lt : d_i * (y - 1) < 3 * A_i :=
    up_step_d_bound hBi_pos hBi_lt (by decide : 1 ≤ 3) hy_ge2 hpow3
  have hdf_id : B_i + d_f = d_i * (y - 1) := by
    have h1 : A_f = B_f + d_f := (Nat.add_sub_cancel' (by omega)).symm
    have h2 : d_i * (y - 1) + B_i * (y - 1) = A_i * (y - 1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have h3 : B_i * (y - 1) + B_i = B_i * y := by
      calc B_i * (y - 1) + B_i = B_i * ((y - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ = B_i * y := by rw [Nat.sub_add_cancel (by omega)]
    omega
  have hdf_lt : d_f < 3 * A_i := by omega
  have hAf_id : d_i * A_f = A_i * (B_i + d_f) := by rw [hAf_eq, hdf_id]; ac_rfl
  have hexp_2i : 2 * 2 ^ i = 2 ^ (s - 2) := by
    have : s - 2 = i + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_comm]
  -- (a) A_f^7 ≤ A₀^(7 * 2^(s - 2)) * d_f^2:
  have hAf7_2 : A_f ^ 7 ≤ A₀ ^ (7 * 2 ^ (s - 2)) * d_f ^ 2 := by
    have hunim2 := unimodal_two_sevenths (by omega : B_i + 1 ≤ A_i) (by omega : 1 ≤ d_f) (by omega : d_f ≤ 3 * A_i) (by omega : 105 ≤ A_i)
    have hAi14 : (A_i ^ 2) ^ 7 ≤ (A₀ ^ (2 * 2 ^ i) * d_i) ^ 7 := Nat.pow_le_pow_left hAi_sq 7
    rw [Nat.mul_pow (A₀ ^ (2 * 2 ^ i)) d_i 7, ← Nat.pow_mul A₀ (2 * 2 ^ i) 7, hexp_2i, Nat.mul_comm (2 ^ (s - 2)) 7] at hAi14
    have hmul : d_i ^ 7 * A_f ^ 7 ≤ d_i ^ 7 * (A₀ ^ (7 * 2 ^ (s - 2)) * d_f ^ 2) := by
      calc d_i ^ 7 * A_f ^ 7 = (d_i * A_f) ^ 7 := (Nat.mul_pow d_i A_f 7).symm
        _ = (A_i * (B_i + d_f)) ^ 7 := by rw [hAf_id]
        _ = A_i ^ 7 * (B_i + d_f) ^ 7 := Nat.mul_pow A_i (B_i + d_f) 7
        _ ≤ A_i ^ 7 * (A_i ^ 7 * d_f ^ 2) := Nat.mul_le_mul_left _ hunim2
        _ = (A_i ^ 2) ^ 7 * d_f ^ 2 := by
            have : A_i ^ 7 * A_i ^ 7 = (A_i ^ 2) ^ 7 := by rw [← Nat.pow_add, ← Nat.pow_mul]
            calc A_i ^ 7 * (A_i ^ 7 * d_f ^ 2) = (A_i ^ 7 * A_i ^ 7) * d_f ^ 2 := by ac_rfl
              _ = (A_i ^ 2) ^ 7 * d_f ^ 2 := by rw [this]
        _ ≤ (A₀ ^ (7 * 2 ^ (s - 2)) * d_i ^ 7) * d_f ^ 2 := Nat.mul_le_mul_right _ hAi14
        _ = d_i ^ 7 * (A₀ ^ (7 * 2 ^ (s - 2)) * d_f ^ 2) := by ac_rfl
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by omega))
  have hAf7_3 : A_f ^ 7 ≤ A₀ ^ (7 * 2 ^ (s - 2)) * d_f ^ 3 := by
    have h23 : d_f ^ 2 ≤ d_f ^ 3 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
    exact Nat.le_trans hAf7_2 (Nat.mul_le_mul_left _ h23)
  -- (b) A_f < 4 * A₀^(2^(s - 2)):
  have hAf_4 : A_f < 4 * A₀ ^ (2 ^ (s - 2)) := by
    have hmul : d_i * A_f < d_i * (4 * A₀ ^ (2 ^ (s - 2))) := by
      calc d_i * A_f = A_i * (B_i + d_f) := hAf_id
        _ < A_i * (4 * A_i) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        _ = 4 * A_i ^ 2 := by rw [Nat.pow_two]; ac_rfl
        _ ≤ 4 * (A₀ ^ (2 * 2 ^ i) * d_i) := Nat.mul_le_mul_left 4 hAi_sq
        _ = d_i * (4 * A₀ ^ (2 ^ (s - 2))) := by rw [hexp_2i]; ac_rfl
    exact Nat.lt_of_mul_lt_mul_left hmul
  -- (c) d_f * y_{s-1} < 2 * A_f (from 2 remaining terms y_{s-1} ≤ y_s):
  have hy_prev_bd : d_f * (ys_all[s - 2]'(by omega)) < 2 * A_f := by
    let y1 := ys_all[s - 2]'(by omega)
    let y2 := ys_all[s - 1]'(by omega)
    have hdrop2 : ys_all.drop (s - 2) = [y1, y2] := by
      have h1 := List.drop_eq_getElem_cons (i := s - 2) (l := ys_all) (by omega)
      have h2 := List.drop_eq_getElem_cons (i := s - 1) (l := ys_all) (by omega)
      have h3 : ys_all.drop s = [] := List.drop_of_length_le (by omega)
      have hsub1 : s - 2 + 1 = s - 1 := by omega
      have hsub2 : s - 1 + 1 = s := by omega
      rw [h1, hsub1, h2, hsub2, h3]
    have hy1_le_y2 : y1 ≤ y2 := by
      have h := nondecreasing_drop hinc (s - 2)
      rw [hdrop2] at h; exact h.1
    have hy1_ge2 : 2 ≤ y1 := hy2 y1 (List.getElem_mem (by omega))
    have hsplit := List.take_append_drop (s - 2) ys_all
    have hmul : A_f * ((y1 - 1) * (y2 - 1)) = B_f * (y1 * y2) := by
      dsimp [A_f, B_f]
      have h1 : A_f * listProdPred (ys_all.drop (s - 2)) = B_f * listProd (ys_all.drop (s - 2)) := by
        dsimp [A_f, B_f]
        rw [Nat.mul_assoc, ← listProdPred_append, hsplit, Nat.mul_assoc, ← listProd_append, hsplit]
        exact heq
      rw [hdrop2] at h1
      simpa [listProd, listProdPred] using h1
    have hrat2 := ratio_mono hy1_ge2 hy1_le_y2
    have hpow2 : A_f * (y1 - 1) ^ 2 ≤ B_f * y1 ^ 2 := by
      have h1 : y2 * (A_f * (y1 - 1) ^ 2) ≤ y2 * (B_f * y1 ^ 2) := by
        calc y2 * (A_f * (y1 - 1) ^ 2)
            = A_f * ((y1 - 1) * (y2 * (y1 - 1))) := by rw [Nat.pow_two]; ac_rfl
          _ ≤ A_f * ((y1 - 1) * (y1 * (y2 - 1))) := Nat.mul_le_mul_left A_f (Nat.mul_le_mul_left _ hrat2)
          _ = y1 * (A_f * ((y1 - 1) * (y2 - 1))) := by ac_rfl
          _ = y1 * (B_f * (y1 * y2)) := by rw [hmul]
          _ = y2 * (B_f * y1 ^ 2) := by rw [Nat.pow_two]; ac_rfl
      exact Nat.le_of_mul_le_mul_left h1 (by omega)
    exact two_term_y_bound hBf_lt hy1_ge2 hpow2
  exact ⟨hBf_lt, hAf7_2, hAf7_3, hAf_4, hy_prev_bd⟩

/-- Helper: product of `s` distinct odd primes `≥ 3` is `≥ 3^s`, and `s + 2 ≤ 3^s` for all `s ≥ 2`. -/
theorem odd_primes_prod_ge_three_pow {L : List Nat} (h : ∀ p ∈ L, 3 ≤ p) :
    3 ^ L.length ≤ listProd L := by
  induction L with
  | nil => simp [listProd]
  | cons p tl ih =>
    simp only [List.length_cons, Nat.pow_succ, listProd]
    have hp := h p (List.Mem.head tl)
    have htl := ih (fun q hq => h q (List.Mem.tail p hq))
    rw [Nat.mul_comm (3 ^ tl.length) 3]
    exact Nat.mul_le_mul hp htl

theorem add_two_le_three_pow : ∀ s, s + 2 ≤ 3 ^ s + 1 := by
  intro s; induction s with
  | zero => decide
  | succ s ih => rw [Nat.pow_succ]; omega

theorem distinct_three_odd_primes_prod_ge_105 {p₁ p₂ p₃ : Nat}
    (h1 : p₁ % 2 = 1) (h2 : p₂ % 2 = 1) (h3 : p₃ % 2 = 1)
    (g1 : 3 ≤ p₁) (g2 : 3 ≤ p₂) (g3 : 3 ≤ p₃)
    (n12 : p₁ ≠ p₂) (n13 : p₁ ≠ p₃) (n23 : p₂ ≠ p₃) :
    105 ≤ p₁ * p₂ * p₃ := by
  -- Sort the three distinct odd integers ≥ 3: their product is ≥ 3 * 5 * 7 = 105!
  by_cases h12 : p₁ < p₂
  · by_cases h23 : p₂ < p₃
    · have : 5 ≤ p₂ := by omega
      have : 7 ≤ p₃ := by omega
      exact Nat.le_trans (by decide : 105 ≤ 3 * 5 * 7) (Nat.mul_le_mul (Nat.mul_le_mul g1 (by omega)) (by omega))
    · by_cases h13 : p₁ < p₃
      · have : 5 ≤ p₃ := by omega
        have : 7 ≤ p₂ := by omega
        calc 105 ≤ 3 * 7 * 5 := by decide
          _ ≤ p₁ * p₂ * p₃ := Nat.mul_le_mul (Nat.mul_le_mul g1 (by omega)) (by omega)
      · have : 5 ≤ p₁ := by omega
        have : 7 ≤ p₂ := by omega
        calc 105 ≤ 5 * 7 * 3 := by decide
          _ ≤ p₁ * p₂ * p₃ := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) g3
  · by_cases h13 : p₁ < p₃
    · have : 5 ≤ p₁ := by omega
      have : 7 ≤ p₃ := by omega
      calc 105 ≤ 5 * 3 * 7 := by decide
        _ ≤ p₁ * p₂ * p₃ := Nat.mul_le_mul (Nat.mul_le_mul (by omega) g2) (by omega)
    · by_cases h23 : p₂ < p₃
      · have : 5 ≤ p₃ := by omega
        have : 7 ≤ p₁ := by omega
        calc 105 ≤ 7 * 3 * 5 := by decide
          _ ≤ p₁ * p₂ * p₃ := Nat.mul_le_mul (Nat.mul_le_mul (by omega) g2) (by omega)
      · have : 5 ≤ p₂ := by omega
        have : 7 ≤ p₁ := by omega
        calc 105 ≤ 7 * 5 * 3 := by decide
          _ ≤ p₁ * p₂ * p₃ := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) g3

theorem distinct_two_odd_primes_prod_ge_15 {p₁ p₂ : Nat}
    (h1 : p₁ % 2 = 1) (h2 : p₂ % 2 = 1) (g1 : 3 ≤ p₁) (g2 : 3 ≤ p₂) (n12 : p₁ ≠ p₂) :
    15 ≤ p₁ * p₂ := by
  by_cases h12 : p₁ < p₂
  · exact Nat.le_trans (by decide : 15 ≤ 3 * 5) (Nat.mul_le_mul g1 (by omega))
  · exact Nat.le_trans (by decide : 15 ≤ 5 * 3) (Nat.mul_le_mul (by omega) g2)

/-- **MAIN THEOREM (Dickson–Nielsen 7/8 Upper Bound):**
    Every odd perfect number `N` with `k = omega N` distinct prime factors satisfies
      `N < 2 ^ (7 * 2 ^ (2 * omega N - 3))`. -/
theorem dickson_nielsen_seven_eighths {N : Nat} (hperf : IsOddPerfect N) :
    N < 2 ^ (7 * 2 ^ (2 * omega N - 3)) := by
  let k := omega N
  have hk3 : 3 ≤ k := omega_ge_three hperf
  have hinit_hv : ValidState N [] [] (primeFactors N) :=
    ⟨by simpa using strictlyInc_nodup (strictlyInc_primeFactors N), fun p => by simp⟩
  have hinit_ne : primeFactors N ≠ [] := by
    intro h
    have h0 : omega N = 0 := by unfold omega; simp [h]
    omega
  have hinit_A : stateA N [] [] ≤ 2 ^ (2 ^ (2 * ([] : List Nat).length + ([] : List Nat).length)) := by
    unfold stateA; simp [blockProd, sigma_one, listProd]
  have hinit_B : stateB N [] [] ≤ 2 ^ (2 ^ (2 * ([] : List Nat).length + ([] : List Nat).length)) := by
    unfold stateB; simp [blockProd, listProdPred]
  rcases alternating_to_final_up hperf (2 * (primeFactors N).length + 0) [] [] (primeFactors N)
      hinit_hv hinit_ne rfl hinit_A hinit_B with
    ⟨T, D, hv, hs1, hB_lt_A, hA_lt, hs1_prev⟩
  let s := D.length
  let A_star := stateA N T D
  let B_star := stateB N T D
  have hsub := validState_sub hv
  have hnd := validState_nodups hv
  have hlen_TD : T.length + s = k := by
    have := validState_len hv; simp at this; exact this
  have hT_pr : ∀ p ∈ T, IsPrime p := fun p hp => (odd_prime_of_mem_primeFactors hperf (hsub.1 p hp)).1
  have hD_odd : ∀ p ∈ D, IsPrime p ∧ p % 2 = 1 ∧ 3 ≤ p := fun p hp =>
    odd_prime_of_mem_primeFactors hperf (hsub.2.1 p hp)
  have hA_ge_prod : blockProd N T * listProd D ≤ A_star := by
    unfold A_star stateA
    exact Nat.mul_le_mul_right _ (sigma_ge_self (blockProd_pos hT_pr))
  -- Split on s = 1, s = 2, and s ≥ 3!
  by_cases hs_eq1 : s = 1
  · -- CASE s = 1: N = M_old * Q^E < 2 * M_old^2, and 2 * M_old ≤ 2^(2^(2*k - 2))!
    have hM_bd := hs1_prev hs_eq1
    cases hDc : D with
    | nil => simp [s, hDc] at hs_eq1
    | cons Q tl =>
      cases tl with
      | cons _ _ => simp [s, hDc] at hs_eq1
      | nil =>
        have hQ_mem : Q ∈ primeFactors N := hsub.2.1 Q (by rw [hDc]; exact List.Mem.head [])
        have ⟨hQp, _, hQ3⟩ := odd_prime_of_mem_primeFactors hperf hQ_mem
        let M := blockProd N T
        let E := vp Q N
        have hE1 : 1 ≤ E := vp_pos_of_dvd hQp hperf.1 ((mem_primeFactors_iff hperf.1).mp hQ_mem).2
        have hM_pos : 0 < M := blockProd_pos hT_pr
        have hN_fac : N = M * Q ^ E := by
          calc N = blockProd N (primeFactors N) := eq_blockProd_primeFactors hperf.1
            _ = blockProd N (T ++ D ++ []) :=
                blockProd_eq_of_nodup_iff (strictlyInc_nodup (strictlyInc_primeFactors N)) hv.nd (fun p => (hv.mem_iff p).symm)
            _ = M * Q ^ E := by simp only [List.append_nil, hDc, blockProd_append, blockProd, Nat.mul_one]; rfl
        have hcop : Nat.gcd M (Q ^ E) = 1 := by
          have h1 := List.nodup_append.mp (by simpa [hDc] using hv.nd : (T ++ [Q]).Nodup)
          exact Nat.Coprime.pow_right E (Nat.Coprime.symm (coprime_prime_blockProd hQp hT_pr (fun h => h1.2.2 Q h Q (List.Mem.head []) rfl)))
        have hQE_dvd : Q ^ E ∣ sigma M := by
          have hsig := sigma_mul_coprime hM_pos (Nat.pow_pos (by omega : 0 < Q)) hcop
          rw [sigma_prime_pow hQp E, ← hN_fac, hperf.2.2, hN_fac] at hsig
          have h1 : Q ^ E ∣ sigmaPow Q E * sigma M := ⟨2 * M, by rw [Nat.mul_comm, ← hsig]; ac_rfl⟩
          exact Nat.Coprime.dvd_of_dvd_mul_left (coprime_prime_pow_sigmaPow hQp E) h1
        have hsigM_lt : sigma M < 2 * M := by
          have hsig := sigma_mul_coprime hM_pos (Nat.pow_pos (by omega : 0 < Q)) hcop
          rw [sigma_prime_pow hQp E, ← hN_fac, hperf.2.2, hN_fac] at hsig
          have h1 : sigma M * Q ^ E < (2 * M) * Q ^ E := by
            calc sigma M * Q ^ E < sigma M * sigmaPow Q E := Nat.mul_lt_mul_of_pos_left (sigmaPow_gt_pow hE1) (sigma_pos hM_pos)
              _ = 2 * (M * Q ^ E) := hsig.symm
              _ = (2 * M) * Q ^ E := by ac_rfl
          exact Nat.lt_of_mul_lt_mul_right h1
        have hQE_lt : Q ^ E < 2 * M := Nat.lt_of_le_of_lt (Nat.le_of_dvd (sigma_pos hM_pos) hQE_dvd) hsigM_lt
        have h2N_lt : 2 * N < (2 * M) ^ 2 := by
          rw [Nat.pow_two]
          calc 2 * N = 2 * (M * Q ^ E) := congrArg (2 * ·) hN_fac
            _ = (2 * M) * Q ^ E := by ac_rfl
            _ < (2 * M) * (2 * M) := Nat.mul_lt_mul_of_pos_left hQE_lt (by omega)
        have hN_lt_pow : N < 2 ^ (2 ^ (2 * k - 1)) := by
          have h1 : 2 * N < 2 ^ (2 ^ (2 * k - 1)) := by
            have hexp : 2 ^ (2 * k - 2) * 2 = 2 ^ (2 * k - 1) := by
              have : 2 * k - 1 = (2 * k - 2) + 1 := by omega
              rw [this, Nat.pow_succ]
            calc 2 * N < (2 * M) ^ 2 := h2N_lt
              _ ≤ (2 ^ (2 ^ (2 * k - 2))) ^ 2 := Nat.pow_le_pow_left hM_bd 2
              _ = 2 ^ (2 ^ (2 * k - 2) * 2) := (Nat.pow_mul 2 _ 2).symm
              _ = 2 ^ (2 ^ (2 * k - 1)) := by rw [hexp]
          omega
        have hexp_le : 2 ^ (2 * k - 1) ≤ 7 * 2 ^ (2 * k - 3) := by
          have h1 : 2 ^ (2 * k - 1) = 4 * 2 ^ (2 * k - 3) := by
            have : 2 * k - 1 = (2 * k - 3) + 2 := by omega
            rw [this, Nat.pow_add]; grind
          rw [h1]; exact Nat.mul_le_mul_right _ (by decide)
        exact Nat.lt_of_lt_of_le hN_lt_pow (Nat.pow_le_pow_right (by decide) hexp_le)
  · -- Now s ≥ 2! Sort D by increasing yVal N: D_s = sortBy (yVal N) D!
    have hs2 : 2 ≤ s := by omega
    let D_s := sortBy (yVal N) D
    let ys_all := D_s.map (yVal N)
    have hDs_len : D_s.length = s := sortBy_length (yVal N) D
    have hys_len : ys_all.length = s := by dsimp [ys_all]; rw [List.length_map, hDs_len]
    have hDs_nd : D_s.Nodup := nodup_sortBy (yVal N) hnd.2.1
    have hDs_mem : ∀ p, p ∈ D_s ↔ p ∈ D := fun p => mem_sortBy_iff (yVal N) p D
    have hDs_odd : ∀ p ∈ D_s, IsPrime p ∧ p % 2 = 1 ∧ 3 ≤ p := fun p hp => hD_odd p ((hDs_mem p).mp hp)
    have hys_inc : Nondecreasing ys_all := nondecreasing_map_sortBy (yVal N) D
    have hys_ge2 : ∀ y ∈ ys_all, 2 ≤ y := by
      intro y hy; rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩
      unfold yVal; exact Nat.le_trans (hDs_odd p hp).1.1 (Nat.le_self_pow (by omega) p)
    have hrat_final : A_star * listProdPred ys_all = B_star * listProd ys_all := by
      have h := state_ratio_eq hperf hv
      simp only [blockProd, sigma_one, Nat.mul_one] at h
      have heq1 : listProd ys_all = listProd (D.map (yVal N)) :=
        listProd_map_eq_of_nodup_iff (yVal N) hDs_nd hnd.2.1 hDs_mem
      have heq2 : listProdPred ys_all = listProdPred (D.map (yVal N)) :=
        listProdPred_map_eq_of_nodup_iff (yVal N) hDs_nd hnd.2.1 hDs_mem
      rw [heq1, heq2]; exact h.symm
    -- Split D_s = L_small ++ [p_prev, Q]!
    let L_small := D_s.take (s - 2)
    let p_prev := D_s[s - 2]'(by omega)
    let Q := D_s[s - 1]'(by omega)
    have hDs_split : D_s = L_small ++ [p_prev, Q] := by
      have h1 := List.take_append_drop (s - 2) D_s
      have h2 := List.drop_eq_getElem_cons (i := s - 2) (l := D_s) (by omega)
      have h3 := List.drop_eq_getElem_cons (i := s - 1) (l := D_s) (by omega)
      have h4 : D_s.drop s = [] := List.drop_of_length_le (by omega)
      have hs_1 : s - 2 + 1 = s - 1 := by omega
      have hs_2 : s - 1 + 1 = s := by omega
      rw [← h1, h2, hs_1, h3, hs_2, h4]
    have hp_mem_Ds : p_prev ∈ D_s := List.getElem_mem (by omega)
    have hQ_mem_Ds : Q ∈ D_s := List.getElem_mem (by omega)
    have ⟨hp_pr, hp_odd, hp3⟩ := hDs_odd p_prev hp_mem_Ds
    have ⟨hQ_pr, hQ_odd, hQ3⟩ := hDs_odd Q hQ_mem_Ds
    have hpQ_ne : p_prev ≠ Q := by
      have hnd2 : [p_prev, Q].Nodup := (List.nodup_append.mp (hDs_split ▸ hDs_nd)).2.1
      intro heq; rcases List.nodup_cons.mp hnd2 with ⟨hnot, _⟩
      exact hnot (by simp [heq])
    -- Set M_small = blockProd N (T ++ L_small), a = vp p_prev N, E = vp Q N!
    let M_small := blockProd N (T ++ L_small)
    let a := vp p_prev N
    let E := vp Q N
    have hL_pr : ∀ r ∈ L_small, IsPrime r := fun r hr => (hDs_odd r (List.mem_of_mem_take hr)).1
    have hTL_pr : ∀ r ∈ T ++ L_small, IsPrime r := fun r hr => by
      rcases List.mem_append.mp hr with h | h; exact hT_pr r h; exact hL_pr r h
    have hM_pos : 0 < M_small := blockProd_pos hTL_pr
    have ha1 : 1 ≤ a := vp_pos_of_dvd hp_pr hperf.1 ((mem_primeFactors_iff hperf.1).mp (hsub.2.1 p_prev ((hDs_mem p_prev).mp hp_mem_Ds))).2
    have hE1 : 1 ≤ E := vp_pos_of_dvd hQ_pr hperf.1 ((mem_primeFactors_iff hperf.1).mp (hsub.2.1 Q ((hDs_mem Q).mp hQ_mem_Ds))).2
    -- Factor N = M_small * p_prev^a * Q^E and coprimality:
    have hT_Ds_nd : (T ++ D_s).Nodup := by
      have h1 := List.nodup_append.mp (by simpa using hv.nd : (T ++ D).Nodup)
      exact List.nodup_append.mpr ⟨h1.1, hDs_nd, fun x hx y hy => h1.2.2 x hx y ((hDs_mem y).mp hy)⟩
    have hsplit_all : T ++ D_s = (T ++ L_small) ++ [p_prev, Q] := by
      rw [hDs_split, List.append_assoc]
    have hN_fac : N = M_small * p_prev ^ a * Q ^ E := by
      calc N = blockProd N (primeFactors N) := eq_blockProd_primeFactors hperf.1
        _ = blockProd N (T ++ D_s) :=
            blockProd_eq_of_nodup_iff (strictlyInc_nodup (strictlyInc_primeFactors N)) hT_Ds_nd (fun r => by
              have := hv.mem_iff r; simp only [List.append_nil, List.mem_append] at this ⊢
              rw [hDs_mem]; exact this.symm)
        _ = blockProd N ((T ++ L_small) ++ [p_prev, Q]) := by rw [hsplit_all]
        _ = M_small * p_prev ^ a * Q ^ E := by
            rw [blockProd_append]; simp only [blockProd, Nat.mul_one, Nat.mul_assoc]; rfl
    have hdisj_all := (List.nodup_append.mp (hsplit_all ▸ hT_Ds_nd)).2.2
    have hcop_Mp : Nat.gcd M_small (p_prev ^ a) = 1 :=
      Nat.Coprime.pow_right a (Nat.Coprime.symm (coprime_prime_blockProd hp_pr hTL_pr
        (fun h => hdisj_all p_prev h p_prev (List.Mem.head [Q]) rfl)))
    have hcop_MQ : Nat.gcd M_small (Q ^ E) = 1 :=
      Nat.Coprime.pow_right E (Nat.Coprime.symm (coprime_prime_blockProd hQ_pr hTL_pr
        (fun h => hdisj_all Q h Q (List.Mem.tail p_prev (List.Mem.head [])) rfl)))
    -- Invoke Lemma 2 (Universal Prime-Power Squeeze)!
    have hsqueeze := prime_power_squeeze hperf hp_pr hp_odd hQ_pr hQ_odd hpQ_ne hM_pos ha1 hE1 hN_fac hcop_Mp hcop_MQ
    -- Key inequality relating M_small, Q, p_prev, L_small, and A_star:
    --   M_small * Q * p_prev * (listProd L_small)^2 ≤ A_star * listProd (L_small.map (yVal N))!
    have hM_bound_core : M_small * Q * p_prev * (listProd L_small) ^ 2 ≤
        A_star * listProd (L_small.map (yVal N)) := by
      have hD_prod : listProd D = listProd L_small * p_prev * Q := by
        rw [listProd_eq_of_nodup_iff hnd.2.1 hDs_nd (fun p => (hDs_mem p).symm),
            hDs_split, listProd_append]
        simp only [listProd, Nat.mul_one]; ac_rfl
      have hL_y : listProd L_small * blockProd N L_small = listProd (L_small.map (yVal N)) := by
        have hgen : ∀ L : List Nat, listProd L * blockProd N L = listProd (L.map (yVal N)) := by
          intro L; induction L with
          | nil => simp [listProd, blockProd]
          | cons r tl ihl =>
            simp only [List.map_cons, listProd, blockProd]
            calc (r * listProd tl) * (r ^ vp r N * blockProd N tl)
                = (r ^ vp r N * r) * (listProd tl * blockProd N tl) := by ac_rfl
              _ = yVal N r * listProd (tl.map (yVal N)) := by rw [← yVal_eq_mul, ihl]
        exact hgen L_small
      dsimp [M_small]
      rw [blockProd_append, Nat.pow_two]
      calc blockProd N T * blockProd N L_small * Q * p_prev * (listProd L_small * listProd L_small)
          = (blockProd N T * (listProd L_small * p_prev * Q)) * (listProd L_small * blockProd N L_small) := by ac_rfl
        _ = (blockProd N T * listProd D) * listProd (L_small.map (yVal N)) := by rw [hD_prod, hL_y]
        _ ≤ A_star * listProd (L_small.map (yVal N)) := Nat.mul_le_mul_right _ hA_ge_prod
    -- Also p_prev^a * p_prev = yVal N p_prev = ys_all[s - 2]!
    have hyp_eq : p_prev ^ a * p_prev = ys_all[s - 2]'(by omega) := by
      dsimp [ys_all]; rw [List.getElem_map]; exact (yVal_eq_mul N p_prev).symm
    -- Now prove N^2 < A_star ^ (7 * 2 ^ (s - 2)) in both `s = 2` and `s ≥ 3`!
    have hN2_lt : N ^ 2 < A_star ^ (7 * 2 ^ (s - 2)) := by
      by_cases hs_eq2 : s = 2
      · -- SUBCASE s = 2!
        have hL_nil : L_small = [] := by dsimp [L_small]; rw [hs_eq2]; simp
        have hM_le : M_small * Q * p_prev ≤ A_star := by
          have h := hM_bound_core
          rw [hL_nil] at h; simpa [listProd] using h
        have hQp_ge15 : 15 ≤ p_prev * Q := distinct_two_odd_primes_prod_ge_15 hp_odd hQ_odd hp3 hQ3 hpQ_ne
        -- Two-term bound on y₁ = ys_all[0]: (A_star - B_star) * y₁ < 2 * A_star => y₁ < 2 * A_star!
        let y1 := ys_all[0]'(by omega)
        let y2 := ys_all[1]'(by omega)
        have hys_pair : ys_all = [y1, y2] := by
          have h1 := List.drop_eq_getElem_cons (i := 0) (l := ys_all) (by omega)
          have h2 := List.drop_eq_getElem_cons (i := 1) (l := ys_all) (by omega)
          have h3 : ys_all.drop 2 = [] := List.drop_of_length_le (by omega)
          simp only [List.drop_zero] at h1
          rw [h1, h2, h3]
        have hy1_le_y2 : y1 ≤ y2 := by rw [hys_pair] at hys_inc; exact hys_inc.1
        have hy1_ge2 : 2 ≤ y1 := hys_ge2 y1 (List.getElem_mem (by omega))
        have hrat2 : A_star * ((y1 - 1) * (y2 - 1)) = B_star * (y1 * y2) := by
          rw [hys_pair] at hrat_final; simpa [listProd, listProdPred] using hrat_final
        have hpow2 : A_star * (y1 - 1) ^ 2 ≤ B_star * y1 ^ 2 := by
          have hrm := ratio_mono hy1_ge2 hy1_le_y2
          have h1 : y2 * (A_star * (y1 - 1) ^ 2) ≤ y2 * (B_star * y1 ^ 2) := by
            calc y2 * (A_star * (y1 - 1) ^ 2) = A_star * ((y1 - 1) * (y2 * (y1 - 1))) := by rw [Nat.pow_two]; ac_rfl
              _ ≤ A_star * ((y1 - 1) * (y1 * (y2 - 1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hrm)
              _ = y1 * (A_star * ((y1 - 1) * (y2 - 1))) := by ac_rfl
              _ = y1 * (B_star * (y1 * y2)) := by rw [hrat2]
              _ = y2 * (B_star * y1 ^ 2) := by rw [Nat.pow_two]; ac_rfl
          exact Nat.le_of_mul_le_mul_left h1 (by omega)
        have hy1_lt : y1 < 2 * A_star := by
          have h := two_term_y_bound hB_lt_A hy1_ge2 hpow2
          have hd1 : 1 ≤ A_star - B_star := by omega
          calc y1 = 1 * y1 := (Nat.one_mul y1).symm
            _ ≤ (A_star - B_star) * y1 := Nat.mul_le_mul_right y1 hd1
            _ < 2 * A_star := h
        have hyp_eq1 : p_prev ^ a * p_prev = y1 := by
          have hg : ys_all[s - 2]'(by omega) = ys_all[0]'(by omega) := by congr 1; omega
          exact hyp_eq.trans hg
        have hA_pos : 1 ≤ A_star := by omega
        have htarget : 7 * 2 ^ (s - 2) = 7 := by rw [hs_eq2]
        rw [htarget]
        -- Check all 4 outcomes of Lemma 2!
        rcases hsqueeze with hO1 | hO2 | hO3 | hO4
        · -- Outcome 1: N < 2 * M_small^2 * p^a => N^2 * (p*Q)^4 * p^2 < 4 * (M*p*Q)^4 * (p^a*p)^2 < 16 * A_*^6 < 225 * A_*^7!
          have hN2 : N ^ 2 < 4 * M_small ^ 4 * (p_prev ^ a) ^ 2 := by
            have h := Nat.pow_lt_pow_left hO1 (by decide : 2 ≠ 0)
            rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul M_small 2 2] at h; exact h
          have hmul : (p_prev * Q) ^ 4 * p_prev ^ 2 * N ^ 2 < (p_prev * Q) ^ 4 * p_prev ^ 2 * A_star ^ 7 := by
            have h16 : 16 ≤ (p_prev * Q) ^ 4 * p_prev ^ 2 := by
              have : 15 ^ 4 * 3 ^ 2 ≤ (p_prev * Q) ^ 4 * p_prev ^ 2 :=
                Nat.mul_le_mul (Nat.pow_le_pow_left hQp_ge15 4) (Nat.pow_le_pow_left hp3 2)
              omega
            calc (p_prev * Q) ^ 4 * p_prev ^ 2 * N ^ 2
                < (p_prev * Q) ^ 4 * p_prev ^ 2 * (4 * M_small ^ 4 * (p_prev ^ a) ^ 2) :=
                  Nat.mul_lt_mul_of_pos_left hN2 (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))
              _ = 4 * (M_small * Q * p_prev) ^ 4 * (p_prev ^ a * p_prev) ^ 2 := by
                  rw [Nat.mul_pow p_prev Q 4, Nat.mul_pow (M_small * Q) p_prev 4, Nat.mul_pow M_small Q 4,
                      Nat.mul_pow (p_prev ^ a) p_prev 2]; ac_rfl
              _ ≤ 4 * A_star ^ 4 * y1 ^ 2 := by
                  rw [hyp_eq1]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hM_le 4))
              _ < 4 * A_star ^ 4 * (2 * A_star) ^ 2 :=
                  Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hy1_lt (by decide)) (Nat.mul_pos (by decide) (Nat.pow_pos hA_pos))
              _ = 16 * A_star ^ 6 := by
                  rw [Nat.mul_pow 2 A_star 2]
                  have : A_star ^ 4 * A_star ^ 2 = A_star ^ 6 := (Nat.pow_add A_star 4 2).symm
                  calc 4 * A_star ^ 4 * (2 ^ 2 * A_star ^ 2) = 16 * (A_star ^ 4 * A_star ^ 2) := by grind
                    _ = 16 * A_star ^ 6 := by rw [this]
              _ ≤ 16 * A_star ^ 7 := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right hA_pos (by decide))
              _ ≤ (p_prev * Q) ^ 4 * p_prev ^ 2 * A_star ^ 7 := Nat.mul_le_mul_right _ h16
          exact Nat.lt_of_mul_lt_mul_left hmul
        · -- Outcome 2: N^2 < 8 * Q * M^5 * (p^a)^2!
          have hmul : (p_prev * Q) ^ 4 * p_prev ^ 3 * N ^ 2 < (p_prev * Q) ^ 4 * p_prev ^ 3 * A_star ^ 7 := by
            have h32 : 32 ≤ (p_prev * Q) ^ 4 * p_prev ^ 3 := by
              have : 15 ^ 4 * 3 ^ 3 ≤ (p_prev * Q) ^ 4 * p_prev ^ 3 :=
                Nat.mul_le_mul (Nat.pow_le_pow_left hQp_ge15 4) (Nat.pow_le_pow_left hp3 3)
              omega
            calc (p_prev * Q) ^ 4 * p_prev ^ 3 * N ^ 2
                < (p_prev * Q) ^ 4 * p_prev ^ 3 * (8 * Q * M_small ^ 5 * (p_prev ^ a) ^ 2) :=
                  Nat.mul_lt_mul_of_pos_left hO2 (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))
              _ = 8 * (M_small * Q * p_prev) ^ 5 * (p_prev ^ a * p_prev) ^ 2 := by
                  rw [Nat.mul_pow p_prev Q 4, Nat.mul_pow (M_small * Q) p_prev 5, Nat.mul_pow M_small Q 5,
                      Nat.mul_pow (p_prev ^ a) p_prev 2]
                  have hQ5 : Q ^ 4 * Q = Q ^ 5 := (Nat.pow_succ Q 4).symm
                  have hp7 : p_prev ^ 4 * p_prev ^ 3 = p_prev ^ 5 * p_prev ^ 2 := by
                    rw [← Nat.pow_add, ← Nat.pow_add]
                  calc p_prev ^ 4 * Q ^ 4 * p_prev ^ 3 * (8 * Q * M_small ^ 5 * (p_prev ^ a) ^ 2)
                      = 8 * M_small ^ 5 * (Q ^ 4 * Q) * (p_prev ^ 4 * p_prev ^ 3) * (p_prev ^ a) ^ 2 := by ac_rfl
                    _ = 8 * M_small ^ 5 * Q ^ 5 * (p_prev ^ 5 * p_prev ^ 2) * (p_prev ^ a) ^ 2 := by rw [hQ5, hp7]
                    _ = 8 * (M_small ^ 5 * Q ^ 5 * p_prev ^ 5) * ((p_prev ^ a) ^ 2 * p_prev ^ 2) := by ac_rfl
              _ ≤ 8 * A_star ^ 5 * y1 ^ 2 := by
                  rw [hyp_eq1]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hM_le 5))
              _ < 8 * A_star ^ 5 * (2 * A_star) ^ 2 :=
                  Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hy1_lt (by decide)) (Nat.mul_pos (by decide) (Nat.pow_pos hA_pos))
              _ = 32 * A_star ^ 7 := by
                  rw [Nat.mul_pow 2 A_star 2]
                  have : A_star ^ 5 * A_star ^ 2 = A_star ^ 7 := (Nat.pow_add A_star 5 2).symm
                  calc 8 * A_star ^ 5 * (2 ^ 2 * A_star ^ 2) = 32 * (A_star ^ 5 * A_star ^ 2) := by grind
                    _ = 32 * A_star ^ 7 := by rw [this]
              _ ≤ (p_prev * Q) ^ 4 * p_prev ^ 3 * A_star ^ 7 := Nat.mul_le_mul_right _ h32
          exact Nat.lt_of_mul_lt_mul_left hmul
        · -- Outcome 3: N^2 < 24 * M^4 * y1^3!
          have hmul : (p_prev * Q) ^ 4 * N ^ 2 < (p_prev * Q) ^ 4 * A_star ^ 7 := by
            have h192 : 192 ≤ (p_prev * Q) ^ 4 := by
              have : 15 ^ 4 ≤ (p_prev * Q) ^ 4 := Nat.pow_le_pow_left hQp_ge15 4
              omega
            have hyp1 : p_prev ^ (a + 1) = y1 := by rw [Nat.pow_succ, hyp_eq1]
            rw [hyp1] at hO3
            calc (p_prev * Q) ^ 4 * N ^ 2
                < (p_prev * Q) ^ 4 * (24 * M_small ^ 4 * y1 ^ 3) := Nat.mul_lt_mul_of_pos_left hO3 (Nat.pow_pos (by omega))
              _ = 24 * (M_small * Q * p_prev) ^ 4 * y1 ^ 3 := by
                  rw [Nat.mul_pow p_prev Q 4, Nat.mul_pow (M_small * Q) p_prev 4, Nat.mul_pow M_small Q 4]; ac_rfl
              _ ≤ 24 * A_star ^ 4 * y1 ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 24 (Nat.pow_le_pow_left hM_le 4))
              _ < 24 * A_star ^ 4 * (2 * A_star) ^ 3 :=
                  Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hy1_lt (by decide)) (Nat.mul_pos (by decide) (Nat.pow_pos hA_pos))
              _ = 192 * A_star ^ 7 := by
                  rw [Nat.mul_pow 2 A_star 3]
                  have : A_star ^ 4 * A_star ^ 3 = A_star ^ 7 := (Nat.pow_add A_star 4 3).symm
                  calc 24 * A_star ^ 4 * (2 ^ 3 * A_star ^ 3) = 192 * (A_star ^ 4 * A_star ^ 3) := by grind
                    _ = 192 * A_star ^ 7 := by rw [this]
              _ ≤ (p_prev * Q) ^ 4 * A_star ^ 7 := Nat.mul_le_mul_right _ h192
          exact Nat.lt_of_mul_lt_mul_left hmul
        · -- Outcome 4: N < 12 * Q * M^3 => N^2 < 144 * Q^2 * M^6!
          have hN2 : N ^ 2 < 144 * Q ^ 2 * M_small ^ 6 := by
            have h := Nat.pow_lt_pow_left hO4 (by decide : 2 ≠ 0)
            rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul M_small 3 2] at h; exact h
          have hmul : (p_prev * Q) ^ 4 * p_prev ^ 2 * N ^ 2 < (p_prev * Q) ^ 4 * p_prev ^ 2 * A_star ^ 7 := by
            have h144 : 144 ≤ (p_prev * Q) ^ 4 * p_prev ^ 2 := by
              have : 15 ^ 4 * 3 ^ 2 ≤ (p_prev * Q) ^ 4 * p_prev ^ 2 :=
                Nat.mul_le_mul (Nat.pow_le_pow_left hQp_ge15 4) (Nat.pow_le_pow_left hp3 2)
              omega
            calc (p_prev * Q) ^ 4 * p_prev ^ 2 * N ^ 2
                < (p_prev * Q) ^ 4 * p_prev ^ 2 * (144 * Q ^ 2 * M_small ^ 6) :=
                  Nat.mul_lt_mul_of_pos_left hN2 (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))
              _ = 144 * (M_small * Q * p_prev) ^ 6 := by
                  rw [Nat.mul_pow p_prev Q 4, Nat.mul_pow (M_small * Q) p_prev 6, Nat.mul_pow M_small Q 6]
                  have hQ6 : Q ^ 4 * Q ^ 2 = Q ^ 6 := (Nat.pow_add Q 4 2).symm
                  have hp6 : p_prev ^ 4 * p_prev ^ 2 = p_prev ^ 6 := (Nat.pow_add p_prev 4 2).symm
                  calc p_prev ^ 4 * Q ^ 4 * p_prev ^ 2 * (144 * Q ^ 2 * M_small ^ 6)
                      = 144 * M_small ^ 6 * (Q ^ 4 * Q ^ 2) * (p_prev ^ 4 * p_prev ^ 2) := by ac_rfl
                    _ = 144 * M_small ^ 6 * Q ^ 6 * p_prev ^ 6 := by rw [hQ6, hp6]
                    _ = 144 * (M_small ^ 6 * Q ^ 6 * p_prev ^ 6) := by ac_rfl
              _ ≤ 144 * A_star ^ 6 := Nat.mul_le_mul_left 144 (Nat.pow_le_pow_left hM_le 6)
              _ ≤ 144 * A_star ^ 7 := Nat.mul_le_mul_left 144 (Nat.pow_le_pow_right hA_pos (by decide))
              _ ≤ (p_prev * Q) ^ 4 * p_prev ^ 2 * A_star ^ 7 := Nat.mul_le_mul_right _ h144
          exact Nat.lt_of_mul_lt_mul_left hmul
      · -- SUBCASE s ≥ 3!
        have hs3 : 3 ≤ s := by omega
        -- Show A_star ≥ 105 and A_star ≥ s + 2!
        have hA_ge_s2 : s + 2 ≤ A_star := by
          have h1 : 3 ^ s ≤ listProd D := odd_primes_prod_ge_three_pow (fun p hp => (hD_odd p hp).2.2)
          have h2 : listProd D ≤ A_star := by
            have hT1 : 1 ≤ blockProd N T := blockProd_pos hT_pr
            calc listProd D = 1 * listProd D := (Nat.one_mul _).symm
              _ ≤ blockProd N T * listProd D := Nat.mul_le_mul_right _ hT1
              _ ≤ A_star := hA_ge_prod
          have h3 : s + 2 ≤ 3 ^ s := by
            have hgen : ∀ n, 3 ≤ n → n + 2 ≤ 3 ^ n := by
              intro n; induction n with
              | zero => omega
              | succ n ihn =>
                intro h
                by_cases h3 : n = 2
                · subst h3; decide
                · have := ihn (by omega); rw [Nat.pow_succ]; omega
            exact hgen s hs3
          omega
        have hA_ge_105 : 105 ≤ A_star := by
          let p₁ := D_s[0]'(by omega)
          have hp1_mem : p₁ ∈ L_small := by
            dsimp [L_small]
            have h := List.getElem_mem (l := D_s.take (s - 2)) (n := 0) (by rw [List.length_take_of_le (by omega)]; omega)
            have heq : (D_s.take (s - 2))[0]'(by rw [List.length_take_of_le (by omega)]; omega) = p₁ := List.getElem_take
            exact heq ▸ h
          have ⟨_, hp1_odd, hp1_3⟩ := hDs_odd p₁ (List.mem_of_mem_take hp1_mem)
          have hdisj_L := (List.nodup_append.mp (hDs_split ▸ hDs_nd)).2.2
          have hp1_ne_pp : p₁ ≠ p_prev := fun h => hdisj_L p₁ hp1_mem p_prev (List.Mem.head [Q]) h
          have hp1_ne_Q : p₁ ≠ Q := fun h => hdisj_L p₁ hp1_mem Q (List.Mem.tail p_prev (List.Mem.head [])) h
          have h105 := distinct_three_odd_primes_prod_ge_105 hp1_odd hp_odd hQ_odd hp1_3 hp3 hQ3 hp1_ne_pp hp1_ne_Q hpQ_ne
          have hL_ge_p1 : p₁ ≤ listProd L_small := by
            have hgen : ∀ L : List Nat, (∀ x ∈ L, 1 ≤ x) → ∀ x ∈ L, x ≤ listProd L := by
              intro L; induction L with
              | nil => intro _ _ h; simp at h
              | cons a tl ihl =>
                intro hpos x hx
                simp only [listProd]
                cases hx with
                | head => exact Nat.le_mul_of_pos_right a (listProd_pos fun z hz => hpos z (List.Mem.tail a hz))
                | tail _ hxt =>
                  calc x ≤ listProd tl := ihl (fun z hz => hpos z (List.Mem.tail a hz)) x hxt
                    _ ≤ a * listProd tl := Nat.le_mul_of_pos_left _ (hpos a (List.Mem.head tl))
            exact hgen L_small (fun r hr => by have := (hL_pr r hr).1; omega) p₁ hp1_mem
          have hD_prod : listProd D = listProd L_small * p_prev * Q := by
            rw [listProd_eq_of_nodup_iff hnd.2.1 hDs_nd (fun p => (hDs_mem p).symm),
                hDs_split, listProd_append]
            simp only [listProd, Nat.mul_one]; ac_rfl
          have hprod_ge : p₁ * p_prev * Q ≤ listProd D := by
            rw [hD_prod]
            exact Nat.mul_le_mul_right Q (Nat.mul_le_mul_right p_prev hL_ge_p1)
          have hT1 : 1 ≤ blockProd N T := blockProd_pos hT_pr
          calc 105 ≤ p₁ * p_prev * Q := h105
            _ ≤ listProd D := hprod_ge
            _ = 1 * listProd D := (Nat.one_mul _).symm
            _ ≤ blockProd N T * listProd D := Nat.mul_le_mul_right _ hT1
            _ ≤ A_star := hA_ge_prod
        -- Also 105 ≤ listProd L_small * p_prev * Q AND 3 ≤ listProd L_small, 15 ≤ p_prev * Q!
        have hQp_ge15 : 15 ≤ p_prev * Q := distinct_two_odd_primes_prod_ge_15 hp_odd hQ_odd hp3 hQ3 hpQ_ne
        have hL_ge3 : 3 ≤ listProd L_small := by
          have h1 := odd_primes_prod_ge_three_pow (L := L_small) (fun r hr => (hDs_odd r (List.mem_of_mem_take hr)).2.2)
          have hlenL : 1 ≤ L_small.length := by dsimp [L_small]; rw [List.length_take_of_le (by omega)]; omega
          exact Nat.le_trans (Nat.le_self_pow (by omega) 3) h1
        have hB_star_pos : 1 ≤ B_star := by
          unfold B_star stateB
          exact Nat.mul_pos (Nat.mul_pos (by decide) (blockProd_pos hT_pr))
            (listProdPred_pos (fun p hp => (hD_odd p hp).1.1))
        -- Invoke final_up_last_step!
        have hlast := final_up_last_step hys_len hs3 hB_star_pos hB_lt_A hA_ge_s2 hA_ge_105 hys_ge2 hys_inc hrat_final
        let A_f := A_star * listProdPred (ys_all.take (s - 2))
        let B_f := B_star * listProd (ys_all.take (s - 2))
        let d_f := A_f - B_f
        have hBf_lt : B_f < A_f := hlast.1
        have hAf7_2 : A_f ^ 7 ≤ A_star ^ (7 * 2 ^ (s - 2)) * d_f ^ 2 := hlast.2.1
        have hAf7_3 : A_f ^ 7 ≤ A_star ^ (7 * 2 ^ (s - 2)) * d_f ^ 3 := hlast.2.2.1
        have hAf_4 : A_f < 4 * A_star ^ (2 ^ (s - 2)) := hlast.2.2.2.1
        have hy_prev_bd : d_f * (ys_all[s - 2]'(by omega)) < 2 * A_f := hlast.2.2.2.2
        -- Final Up-phase ratio bound on L_small: 10 * listProd (L_small.map (yVal N)) < 11 * listProdPred (L_small.map (yVal N))!
        have hL_nd : L_small.Nodup := (List.nodup_append.mp (hDs_split ▸ hDs_nd)).1
        have hL_ratio := final_up_ratio_lt_11_10 hperf hL_nd
          (fun p hp => hsub.2.1 p ((hDs_mem p).mp (List.mem_of_mem_take hp)))
        have hys_take_L : ys_all.take (s - 2) = L_small.map (yVal N) := (List.map_take).symm
        -- Combine hM_bound_core with hL_ratio:
        --   10 * M_small * Q * p_prev * (listProd L_small)^2 < 11 * A_f!
        have hM_Af : 10 * (M_small * Q * p_prev * (listProd L_small) ^ 2) < 11 * A_f := by
          dsimp [A_f]; rw [hys_take_L]
          calc 10 * (M_small * Q * p_prev * (listProd L_small) ^ 2)
              ≤ 10 * (A_star * listProd (L_small.map (yVal N))) := Nat.mul_le_mul_left 10 hM_bound_core
            _ = A_star * (10 * listProd (L_small.map (yVal N))) := by ac_rfl
            _ < A_star * (11 * listProdPred (L_small.map (yVal N))) := Nat.mul_lt_mul_of_pos_left hL_ratio (by omega)
            _ = 11 * (A_star * listProdPred (L_small.map (yVal N))) := by ac_rfl
        let X := Q * p_prev * (listProd L_small) ^ 2
        have hX_ge : 135 ≤ X := by
          dsimp [X]
          have hL2 : 9 ≤ (listProd L_small) ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hL_ge3 hL_ge3
          have h1 : 15 * 9 ≤ (p_prev * Q) * (listProd L_small) ^ 2 := Nat.mul_le_mul hQp_ge15 hL2
          calc 135 = 15 * 9 := rfl
            _ ≤ (p_prev * Q) * (listProd L_small) ^ 2 := h1
            _ = Q * p_prev * (listProd L_small) ^ 2 := by ac_rfl
        have h10MX : 10 * (M_small * X) < 11 * A_f := by
          dsimp [X]
          calc 10 * (M_small * (Q * p_prev * (listProd L_small) ^ 2))
              = 10 * (M_small * Q * p_prev * (listProd L_small) ^ 2) := by ac_rfl
            _ < 11 * A_f := hM_Af
        have hAf_pos : 1 ≤ A_f := by omega
        have hdf_pos : 1 ≤ d_f := by omega
        have hA_pow_pos : 1 ≤ A_star ^ (2 ^ (s - 2)) := Nat.pow_pos (by omega)
        -- Helper: from A_f^6 ≤ A_f^7 and A_f^7 ≤ A_star^(7*2^(s-2)) * d_f^2:
        -- Check ALL 4 outcomes of Lemma 2!
        rcases hsqueeze with hO1 | hO2 | hO3 | hO4
        · -- Outcome 1: N < 2 * M^2 * p^a => N^2 < 4 * M^4 * (p^a)^2!
          -- Multiply by (10 * X)^4 * (d_f * p_prev)^2:
          --   LHS < 4 * (10*M*X)^4 * (d_f * (p^a * p_prev))^2 < 4 * (11*A_f)^4 * (2*A_f)^2 = 16 * 11^4 * A_f^6!
          --   And (10 * X)^4 * p_prev^2 ≥ 1350^4 * 9 >> 16 * 11^4 = 234256!
          --   Wait: we also have d_f^2 on LHS vs d_f^2 on RHS (from A_f^7 ≤ A_star^(7*2^(s-2)) * d_f^2)!
          have hN2 : N ^ 2 < 4 * M_small ^ 4 * (p_prev ^ a) ^ 2 := by
            have h := Nat.pow_lt_pow_left hO1 (by decide : 2 ≠ 0)
            rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul M_small 2 2] at h; exact h
          have hC : 16 * 11 ^ 4 ≤ (10 * X) ^ 4 * p_prev ^ 2 := by
            have h1 : 1350 ≤ 10 * X := by omega
            have h2 : 1350 ^ 4 * 3 ^ 2 ≤ (10 * X) ^ 4 * p_prev ^ 2 :=
              Nat.mul_le_mul (Nat.pow_le_pow_left h1 4) (Nat.pow_le_pow_left hp3 2)
            have h3 : 16 * 11 ^ 4 ≤ 1350 ^ 4 * 3 ^ 2 := by decide
            omega
          have hmul : (10 * X) ^ 4 * (d_f * p_prev) ^ 2 * N ^ 2 <
              (10 * X) ^ 4 * (d_f * p_prev) ^ 2 * A_star ^ (7 * 2 ^ (s - 2)) := by
            calc (10 * X) ^ 4 * (d_f * p_prev) ^ 2 * N ^ 2
                < (10 * X) ^ 4 * (d_f * p_prev) ^ 2 * (4 * M_small ^ 4 * (p_prev ^ a) ^ 2) :=
                  Nat.mul_lt_mul_of_pos_left hN2 (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (Nat.mul_pos hdf_pos (by omega))))
              _ = 4 * (10 * (M_small * X)) ^ 4 * (d_f * (p_prev ^ a * p_prev)) ^ 2 := by
                  rw [Nat.mul_pow 10 X 4, Nat.mul_pow d_f p_prev 2, Nat.mul_pow 10 (M_small * X) 4,
                      Nat.mul_pow M_small X 4, Nat.mul_pow d_f (p_prev ^ a * p_prev) 2, Nat.mul_pow (p_prev ^ a) p_prev 2]; ac_rfl
              _ < 4 * (11 * A_f) ^ 4 * (2 * A_f) ^ 2 := by
                  rw [hyp_eq]
                  have h1 := Nat.pow_lt_pow_left h10MX (by decide : 4 ≠ 0)
                  have h2 := Nat.pow_lt_pow_left hy_prev_bd (by decide : 2 ≠ 0)
                  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_pos_left h1 (by decide)) h2
              _ = (16 * 11 ^ 4) * A_f ^ 6 := by
                  rw [Nat.mul_pow 11 A_f 4, Nat.mul_pow 2 A_f 2]
                  have h6 : A_f ^ 4 * A_f ^ 2 = A_f ^ 6 := (Nat.pow_add A_f 4 2).symm
                  calc 4 * (11 ^ 4 * A_f ^ 4) * (2 ^ 2 * A_f ^ 2) = (16 * 11 ^ 4) * (A_f ^ 4 * A_f ^ 2) := by grind
                    _ = (16 * 11 ^ 4) * A_f ^ 6 := by rw [h6]
              _ ≤ (16 * 11 ^ 4) * A_f ^ 7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hAf_pos (by decide))
              _ ≤ (16 * 11 ^ 4) * (A_star ^ (7 * 2 ^ (s - 2)) * d_f ^ 2) := Nat.mul_le_mul_left _ hAf7_2
              _ ≤ ((10 * X) ^ 4 * p_prev ^ 2) * (A_star ^ (7 * 2 ^ (s - 2)) * d_f ^ 2) := Nat.mul_le_mul_right _ hC
              _ = (10 * X) ^ 4 * (d_f * p_prev) ^ 2 * A_star ^ (7 * 2 ^ (s - 2)) := by rw [Nat.mul_pow d_f p_prev 2]; ac_rfl
          exact Nat.lt_of_mul_lt_mul_left hmul
        · -- Outcome 2: N^2 < 8 * Q * M^5 * (p^a)^2!
          -- Multiply by 10^5 * X^5 / Q * (d_f * p_prev)^2: wait, even simpler, multiply by (10 * X)^5 * d_f^2 * p_prev^2
          -- and notice LHS has Q inside X^5 and Q in 8*Q, wait: we want (10*M*X)^5 = 10^5 * M^5 * Q^5 * p^5 * L^10!
          -- So multiply N^2 < 8 * Q * M^5 * (p^a)^2 by 10^5 * Q^4 * p_prev^7 * (listProd L_small)^10 * d_f^2!
          -- Check constant: 10^5 * Q^4 * p_prev^7 * L^10 = 10^5 * (p_prev*Q)^4 * p_prev^3 * L^10 ≥ 10^5 * 15^4 * 3^3 * 3^10!
          -- RHS gets 8 * (10*M*X)^5 * (d_f * y_{s-1})^2 < 32 * 11^5 * A_f^7 ≤ 32 * 11^5 * A_star^(7*2^(s-2)) * d_f^2!
          -- Compare 32 * 11^5 = 5,153,632 with 10^5 * 15^4 * 3^3 = 136,687,500,000!! (Factor of 26,000 to spare!)
          let K := 10 ^ 5 * Q ^ 4 * p_prev ^ 7 * (listProd L_small) ^ 10
          have hK_ge : 32 * 11 ^ 5 ≤ K := by
            dsimp [K]
            have h1 : 10 ^ 5 * 15 ^ 4 * 3 ^ 3 * 3 ^ 10 ≤ K := by
              have hQp4 : 15 ^ 4 ≤ (p_prev * Q) ^ 4 := Nat.pow_le_pow_left hQp_ge15 4
              have hp3_3 : 3 ^ 3 ≤ p_prev ^ 3 := Nat.pow_le_pow_left hp3 3
              have hL10 : 3 ^ 10 ≤ (listProd L_small) ^ 10 := Nat.pow_le_pow_left hL_ge3 10
              have hKeq : K = 10 ^ 5 * (p_prev * Q) ^ 4 * p_prev ^ 3 * (listProd L_small) ^ 10 := by
                dsimp [K]; rw [Nat.mul_pow p_prev Q 4]
                have hp7 : p_prev ^ 4 * p_prev ^ 3 = p_prev ^ 7 := (Nat.pow_add p_prev 4 3).symm
                calc 10 ^ 5 * Q ^ 4 * p_prev ^ 7 * (listProd L_small) ^ 10
                    = 10 ^ 5 * Q ^ 4 * (p_prev ^ 4 * p_prev ^ 3) * (listProd L_small) ^ 10 := by rw [hp7]
                  _ = 10 ^ 5 * (p_prev ^ 4 * Q ^ 4) * p_prev ^ 3 * (listProd L_small) ^ 10 := by ac_rfl
              rw [hKeq]
              exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hQp4) hp3_3) hL10
            have h2 : 32 * 11 ^ 5 ≤ 10 ^ 5 * 15 ^ 4 * 3 ^ 3 * 3 ^ 10 := by decide
            exact Nat.le_trans h2 h1
          have hmul : K * d_f ^ 2 * N ^ 2 < K * d_f ^ 2 * A_star ^ (7 * 2 ^ (s - 2)) := by
            calc K * d_f ^ 2 * N ^ 2
                < K * d_f ^ 2 * (8 * Q * M_small ^ 5 * (p_prev ^ a) ^ 2) :=
                  Nat.mul_lt_mul_of_pos_left hO2 (Nat.mul_pos (by omega) (Nat.pow_pos hdf_pos))
              _ = 8 * (10 * (M_small * X)) ^ 5 * (d_f * (p_prev ^ a * p_prev)) ^ 2 := by
                  dsimp [K, X]
                  rw [Nat.mul_pow 10 (M_small * (Q * p_prev * (listProd L_small) ^ 2)) 5,
                      Nat.mul_pow M_small _ 5, Nat.mul_pow (Q * p_prev) _ 5, Nat.mul_pow Q p_prev 5,
                      ← Nat.pow_mul (listProd L_small) 2 5,
                      Nat.mul_pow d_f (p_prev ^ a * p_prev) 2, Nat.mul_pow (p_prev ^ a) p_prev 2]
                  have hQ5 : Q ^ 4 * Q = Q ^ 5 := (Nat.pow_succ Q 4).symm
                  have hp7 : p_prev ^ 7 = p_prev ^ 5 * p_prev ^ 2 := Nat.pow_add p_prev 5 2
                  calc 10 ^ 5 * Q ^ 4 * p_prev ^ 7 * (listProd L_small) ^ 10 * d_f ^ 2 * (8 * Q * M_small ^ 5 * (p_prev ^ a) ^ 2)
                      = 8 * 10 ^ 5 * M_small ^ 5 * (Q ^ 4 * Q) * p_prev ^ 7 * (listProd L_small) ^ 10 * d_f ^ 2 * (p_prev ^ a) ^ 2 := by ac_rfl
                    _ = 8 * 10 ^ 5 * M_small ^ 5 * Q ^ 5 * (p_prev ^ 5 * p_prev ^ 2) * (listProd L_small) ^ 10 * d_f ^ 2 * (p_prev ^ a) ^ 2 := by rw [hQ5, hp7]
                    _ = 8 * (10 ^ 5 * (M_small ^ 5 * (Q ^ 5 * p_prev ^ 5 * (listProd L_small) ^ 10))) * (d_f ^ 2 * ((p_prev ^ a) ^ 2 * p_prev ^ 2)) := by ac_rfl
              _ < 8 * (11 * A_f) ^ 5 * (2 * A_f) ^ 2 := by
                  rw [hyp_eq]
                  exact Nat.mul_lt_mul_of_lt_of_lt
                    (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h10MX (by decide : 5 ≠ 0)) (by decide))
                    (Nat.pow_lt_pow_left hy_prev_bd (by decide : 2 ≠ 0))
              _ = (32 * 11 ^ 5) * A_f ^ 7 := by
                  rw [Nat.mul_pow 11 A_f 5, Nat.mul_pow 2 A_f 2]
                  have h7 : A_f ^ 5 * A_f ^ 2 = A_f ^ 7 := (Nat.pow_add A_f 5 2).symm
                  calc 8 * (11 ^ 5 * A_f ^ 5) * (2 ^ 2 * A_f ^ 2) = (32 * 11 ^ 5) * (A_f ^ 5 * A_f ^ 2) := by grind
                    _ = (32 * 11 ^ 5) * A_f ^ 7 := by rw [h7]
              _ ≤ (32 * 11 ^ 5) * (A_star ^ (7 * 2 ^ (s - 2)) * d_f ^ 2) := Nat.mul_le_mul_left _ hAf7_2
              _ ≤ K * (A_star ^ (7 * 2 ^ (s - 2)) * d_f ^ 2) := Nat.mul_le_mul_right _ hK_ge
              _ = K * d_f ^ 2 * A_star ^ (7 * 2 ^ (s - 2)) := by ac_rfl
          exact Nat.lt_of_mul_lt_mul_left hmul
        · -- Outcome 3: N^2 < 24 * M^4 * (p^(a+1))^3!
          -- Multiply by (10 * X)^4 * d_f^3!
          -- LHS < 24 * (10*M*X)^4 * (d_f * y_{s-1})^3 < 192 * 11^4 * A_f^7 ≤ 192 * 11^4 * A_star^(7*2^(s-2)) * d_f^3!
          -- Compare 192 * 11^4 = 2,811,072 with (10 * X)^4 ≥ 1350^4 = 3,321,506,250,000!!
          have hC : 192 * 11 ^ 4 ≤ (10 * X) ^ 4 := by
            have h1 : 1350 ≤ 10 * X := by omega
            exact Nat.le_trans (by decide : 192 * 11 ^ 4 ≤ 1350 ^ 4) (Nat.pow_le_pow_left h1 4)
          have hyp_s2 : p_prev ^ (a + 1) = ys_all[s - 2]'(by omega) := by rw [Nat.pow_succ, hyp_eq]
          rw [hyp_s2] at hO3
          have hmul : (10 * X) ^ 4 * d_f ^ 3 * N ^ 2 < (10 * X) ^ 4 * d_f ^ 3 * A_star ^ (7 * 2 ^ (s - 2)) := by
            calc (10 * X) ^ 4 * d_f ^ 3 * N ^ 2
                < (10 * X) ^ 4 * d_f ^ 3 * (24 * M_small ^ 4 * (ys_all[s - 2]'(by omega)) ^ 3) :=
                  Nat.mul_lt_mul_of_pos_left hO3 (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos hdf_pos))
              _ = 24 * (10 * (M_small * X)) ^ 4 * (d_f * (ys_all[s - 2]'(by omega))) ^ 3 := by
                  rw [Nat.mul_pow 10 X 4, Nat.mul_pow 10 (M_small * X) 4, Nat.mul_pow M_small X 4,
                      Nat.mul_pow d_f _ 3]; ac_rfl
              _ < 24 * (11 * A_f) ^ 4 * (2 * A_f) ^ 3 :=
                  Nat.mul_lt_mul_of_lt_of_lt
                    (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h10MX (by decide : 4 ≠ 0)) (by decide))
                    (Nat.pow_lt_pow_left hy_prev_bd (by decide : 3 ≠ 0))
              _ = (192 * 11 ^ 4) * A_f ^ 7 := by
                  rw [Nat.mul_pow 11 A_f 4, Nat.mul_pow 2 A_f 3]
                  have h7 : A_f ^ 4 * A_f ^ 3 = A_f ^ 7 := (Nat.pow_add A_f 4 3).symm
                  calc 24 * (11 ^ 4 * A_f ^ 4) * (2 ^ 3 * A_f ^ 3) = (192 * 11 ^ 4) * (A_f ^ 4 * A_f ^ 3) := by grind
                    _ = (192 * 11 ^ 4) * A_f ^ 7 := by rw [h7]
              _ ≤ (192 * 11 ^ 4) * (A_star ^ (7 * 2 ^ (s - 2)) * d_f ^ 3) := Nat.mul_le_mul_left _ hAf7_3
              _ ≤ (10 * X) ^ 4 * (A_star ^ (7 * 2 ^ (s - 2)) * d_f ^ 3) := Nat.mul_le_mul_right _ hC
              _ = (10 * X) ^ 4 * d_f ^ 3 * A_star ^ (7 * 2 ^ (s - 2)) := by ac_rfl
          exact Nat.lt_of_mul_lt_mul_left hmul
        · -- Outcome 4: N < 12 * Q * M^3 => N^2 < 144 * Q^2 * M^6!
          -- Multiply by 10^6 * Q^4 * p_prev^6 * (listProd L_small)^12!
          -- RHS gets 144 * (10*M*X)^6 < 144 * (11 * A_f)^6 < 144 * 11^6 * 4^6 * A_star^(6 * 2^(s - 2))!
          -- Check constant: 144 * 11^6 * 4^6 = 1,045,094,400,000? Wait: 144 * 1771561 * 4096 = 1,044,904,882,176!
          -- Check LHS multiplier: 10^6 * Q^4 * p_prev^6 * L^12 = 10^6 * (p_prev*Q)^4 * p_prev^2 * L^12
          --   ≥ 10^6 * 15^4 * 3^2 * 3^12 = 10^6 * 50625 * 9 * 531441 = 242,137,815,625,000,000 >> 1.045e12!!
          -- (Factor of 230,000 to spare!)
          have hN2 : N ^ 2 < 144 * Q ^ 2 * M_small ^ 6 := by
            have h := Nat.pow_lt_pow_left hO4 (by decide : 2 ≠ 0)
            rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul M_small 3 2] at h; exact h
          let K := 10 ^ 6 * Q ^ 4 * p_prev ^ 6 * (listProd L_small) ^ 12
          have hK_ge : 144 * 11 ^ 6 * 4 ^ 6 ≤ K := by
            have h1 : 10 ^ 6 * 15 ^ 4 * 3 ^ 2 * 3 ^ 12 ≤ K := by
              have hQp4 : 15 ^ 4 ≤ (p_prev * Q) ^ 4 := Nat.pow_le_pow_left hQp_ge15 4
              have hp2 : 3 ^ 2 ≤ p_prev ^ 2 := Nat.pow_le_pow_left hp3 2
              have hL12 : 3 ^ 12 ≤ (listProd L_small) ^ 12 := Nat.pow_le_pow_left hL_ge3 12
              have hKeq : K = 10 ^ 6 * (p_prev * Q) ^ 4 * p_prev ^ 2 * (listProd L_small) ^ 12 := by
                dsimp [K]; rw [Nat.mul_pow p_prev Q 4]
                have hp6 : p_prev ^ 4 * p_prev ^ 2 = p_prev ^ 6 := (Nat.pow_add p_prev 4 2).symm
                calc 10 ^ 6 * Q ^ 4 * p_prev ^ 6 * (listProd L_small) ^ 12
                    = 10 ^ 6 * Q ^ 4 * (p_prev ^ 4 * p_prev ^ 2) * (listProd L_small) ^ 12 := by rw [hp6]
                  _ = 10 ^ 6 * (p_prev ^ 4 * Q ^ 4) * p_prev ^ 2 * (listProd L_small) ^ 12 := by ac_rfl
              rw [hKeq]
              exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hQp4) hp2) hL12
            have h2 : 144 * 11 ^ 6 * 4 ^ 6 ≤ 10 ^ 6 * 15 ^ 4 * 3 ^ 2 * 3 ^ 12 := by decide
            omega
          have hmul : K * N ^ 2 < K * A_star ^ (7 * 2 ^ (s - 2)) := by
            have hA6_le_A7 : A_star ^ (6 * 2 ^ (s - 2)) ≤ A_star ^ (7 * 2 ^ (s - 2)) :=
              Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by decide))
            calc K * N ^ 2
                < K * (144 * Q ^ 2 * M_small ^ 6) := Nat.mul_lt_mul_of_pos_left hN2 (by omega)
              _ = 144 * (10 * (M_small * X)) ^ 6 := by
                  dsimp [K, X]
                  rw [Nat.mul_pow 10 (M_small * (Q * p_prev * (listProd L_small) ^ 2)) 6,
                      Nat.mul_pow M_small _ 6, Nat.mul_pow (Q * p_prev) _ 6, Nat.mul_pow Q p_prev 6,
                      ← Nat.pow_mul (listProd L_small) 2 6]
                  have hQ6 : Q ^ 4 * Q ^ 2 = Q ^ 6 := (Nat.pow_add Q 4 2).symm
                  calc 10 ^ 6 * Q ^ 4 * p_prev ^ 6 * (listProd L_small) ^ 12 * (144 * Q ^ 2 * M_small ^ 6)
                      = 144 * 10 ^ 6 * M_small ^ 6 * (Q ^ 4 * Q ^ 2) * p_prev ^ 6 * (listProd L_small) ^ 12 := by ac_rfl
                    _ = 144 * 10 ^ 6 * M_small ^ 6 * Q ^ 6 * p_prev ^ 6 * (listProd L_small) ^ 12 := by rw [hQ6]
                    _ = 144 * (10 ^ 6 * (M_small ^ 6 * (Q ^ 6 * p_prev ^ 6 * (listProd L_small) ^ 12))) := by ac_rfl
              _ < 144 * (11 * A_f) ^ 6 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h10MX (by decide : 6 ≠ 0)) (by decide)
              _ < 144 * (11 * (4 * A_star ^ (2 ^ (s - 2)))) ^ 6 :=
                  Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (Nat.mul_lt_mul_of_pos_left hAf_4 (by decide)) (by decide : 6 ≠ 0)) (by decide)
              _ = (144 * 11 ^ 6 * 4 ^ 6) * A_star ^ (6 * 2 ^ (s - 2)) := by
                  rw [Nat.mul_pow 11 _ 6, Nat.mul_pow 4 _ 6, ← Nat.pow_mul, Nat.mul_comm (2 ^ (s - 2)) 6]; ac_rfl
              _ ≤ (144 * 11 ^ 6 * 4 ^ 6) * A_star ^ (7 * 2 ^ (s - 2)) := Nat.mul_le_mul_left _ hA6_le_A7
              _ ≤ K * A_star ^ (7 * 2 ^ (s - 2)) := Nat.mul_le_mul_right _ hK_ge
          exact Nat.lt_of_mul_lt_mul_left hmul
    -- Finally, deduce N < 2 ^ (7 * 2 ^ (2 * k - 3)) from N^2 < A_star ^ (7 * 2 ^ (s - 2)) and A_star < 2^(2^(2*k - s))!
    have hN2_final : N ^ 2 < (2 ^ (7 * 2 ^ (2 * k - 3))) ^ 2 := by
      have hexp1 : 2 ^ (2 * k - s) * (7 * 2 ^ (s - 2)) = 7 * 2 ^ (2 * k - 2) := by
        have hadd : (2 * k - s) + (s - 2) = 2 * k - 2 := by omega
        calc 2 ^ (2 * k - s) * (7 * 2 ^ (s - 2)) = 7 * (2 ^ (2 * k - s) * 2 ^ (s - 2)) := by ac_rfl
          _ = 7 * 2 ^ ((2 * k - s) + (s - 2)) := by rw [← Nat.pow_add]
          _ = 7 * 2 ^ (2 * k - 2) := by rw [hadd]
      have hexp2 : 7 * 2 ^ (2 * k - 3) * 2 = 7 * 2 ^ (2 * k - 2) := by
        have h1 : 2 * k - 2 = (2 * k - 3) + 1 := by omega
        rw [h1, Nat.pow_succ]; ac_rfl
      calc N ^ 2 < A_star ^ (7 * 2 ^ (s - 2)) := hN2_lt
        _ < (2 ^ (2 ^ (2 * k - s))) ^ (7 * 2 ^ (s - 2)) :=
            Nat.pow_lt_pow_left hA_lt (by have := Nat.pow_pos (a := 2) (n := s - 2) (by decide); omega)
        _ = 2 ^ (2 ^ (2 * k - s) * (7 * 2 ^ (s - 2))) := (Nat.pow_mul 2 _ _).symm
        _ = 2 ^ (7 * 2 ^ (2 * k - 2)) := by rw [hexp1]
        _ = 2 ^ (7 * 2 ^ (2 * k - 3) * 2) := by rw [← hexp2]
        _ = (2 ^ (7 * 2 ^ (2 * k - 3))) ^ 2 := Nat.pow_mul 2 _ 2
    exact lt_of_pow_lt_pow hN2_final

/-- **Corollary (8th-Power Form):**
    Every odd perfect number `N` with `k = omega N` satisfies `N^8 < 2^(7 * 4^k)`. -/
theorem dickson_nielsen_pow8 {N : Nat} (hperf : IsOddPerfect N) :
    N ^ 8 < 2 ^ (7 * 4 ^ omega N) := by
  have hk3 : 3 ≤ omega N := omega_ge_three hperf
  have h1 := dickson_nielsen_seven_eighths hperf
  have hpow := Nat.pow_lt_pow_left h1 (by decide : 8 ≠ 0)
  rw [← Nat.pow_mul] at hpow
  have hexp : 7 * 2 ^ (2 * omega N - 3) * 8 = 7 * 4 ^ omega N := by
    have h4 : 4 ^ omega N = 2 ^ (2 * omega N) := by
      have : (4 : Nat) = 2 ^ 2 := rfl
      rw [this, ← Nat.pow_mul]
    have h8 : (8 : Nat) = 2 ^ 3 := rfl
    have hadd : (2 * omega N - 3) + 3 = 2 * omega N := by omega
    rw [h4, h8]
    calc 7 * 2 ^ (2 * omega N - 3) * 2 ^ 3 = 7 * (2 ^ (2 * omega N - 3) * 2 ^ 3) := by ac_rfl
      _ = 7 * 2 ^ ((2 * omega N - 3) + 3) := by rw [← Nat.pow_add]
      _ = 7 * 2 ^ (2 * omega N) := by rw [hadd]
  rwa [hexp] at hpow

end DicksonNielsen
