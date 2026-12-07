/-
  PrimePowerSqueeze.lean
  ======================
  Pure Lean 4 (v4.36.0, core + Init only, zero Mathlib) proof of Lemma 2
  (Universal Prime-Power Squeeze):

    Let `N = M_small * p^a * Q^E` be an odd perfect number with `p, Q` distinct odd primes,
    `1 ≤ a`, `1 ≤ E`, `0 < M_small`, and `gcd(M_small, p^a) = gcd(M_small, Q^E) = 1`.
    Set `y_p := p^(a + 1)`. Then at least one of the following four inequalities holds:
      (1) `N < 2 * M_small^2 * p^a`
      (2) `N^2 < 8 * Q * M_small^5 * (p^a)^2`
      (3) `N^2 < 24 * M_small^4 * y_p^3`
      (4) `N < 12 * Q * M_small^3`
-/

import Foundation

namespace DicksonNielsen

theorem pow_odd_of_odd {x : Nat} (hx : x % 2 = 1) (k : Nat) : x ^ k % 2 = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih, hx]

theorem dvd_sub_of_dvd {P A B : Nat} (_hAB : B ≤ A) (hA : P ∣ A) (hB : P ∣ B) : P ∣ A - B := by
  rcases hA with ⟨k1, hk1⟩
  rcases hB with ⟨k2, hk2⟩
  refine ⟨k1 - k2, ?_⟩
  rw [Nat.mul_sub_left_distrib, ← hk1, ← hk2]

/-- **Lemma 2 (Universal Prime-Power Squeeze):**
    For any odd perfect number `N = M_small * p^a * Q^E` factored into three pairwise coprime
    parts with `p, Q` distinct odd primes and `a, E ≥ 1`, at least one of the four integer
    squeeze bounds holds (with `yp := p^(a + 1)`). -/
theorem prime_power_squeeze {N M_small p a Q E : Nat}
    (hperf : IsOddPerfect N)
    (hp : IsPrime p) (hp_odd : p % 2 = 1)
    (hQ : IsPrime Q) (hQ_odd : Q % 2 = 1)
    (hpQ : p ≠ Q)
    (hM_pos : 0 < M_small) (ha : 1 ≤ a) (hE : 1 ≤ E)
    (hN : N = M_small * p ^ a * Q ^ E)
    (hcop_Mp : Nat.gcd M_small (p ^ a) = 1)
    (hcop_MQ : Nat.gcd M_small (Q ^ E) = 1) :
    N < 2 * M_small ^ 2 * p ^ a ∨
    N ^ 2 < 8 * Q * M_small ^ 5 * (p ^ a) ^ 2 ∨
    N ^ 2 < 24 * M_small ^ 4 * (p ^ (a + 1)) ^ 3 ∨
    N < 12 * Q * M_small ^ 3 := by
  have hp3 : 3 ≤ p := odd_prime_ge_three hp hp_odd
  have hQ3 : 3 ≤ Q := odd_prime_ge_three hQ hQ_odd
  have hpa_pos : 0 < p ^ a := Nat.pow_pos (by omega)
  have hQE_pos : 0 < Q ^ E := Nat.pow_pos (by omega)
  have hMpa_pos : 0 < M_small * p ^ a := Nat.mul_pos hM_pos hpa_pos
  have hcop_pQ : Nat.gcd (p ^ a) (Q ^ E) = 1 :=
    Nat.Coprime.pow_left a (Nat.Coprime.pow_right E (prime_coprime_of_ne hp hQ hpQ))
  have hcop_Mpa_Q : Nat.gcd (M_small * p ^ a) (Q ^ E) = 1 :=
    Nat.Coprime.mul_left hcop_MQ hcop_pQ
  -- Multiplicativity of sigma: sigma(M_small) * sigmaPow p a * sigmaPow Q E = 2 * M_small * p^a * Q^E.
  have hsig_eq : sigma M_small * sigmaPow p a * sigmaPow Q E = 2 * (M_small * p ^ a * Q ^ E) := by
    have h1 := sigma_mul_coprime hMpa_pos hQE_pos hcop_Mpa_Q
    have h2 := sigma_mul_coprime hM_pos hpa_pos hcop_Mp
    rw [sigma_prime_pow hp a] at h2
    rw [sigma_prime_pow hQ E, h2] at h1
    rw [← h1, ← hN, hperf.2.2, hN]
  -- Also sigma M_small < 2 * M_small (since M_small * (p^a * Q^E) = N and sigma(p^a * Q^E) > p^a * Q^E).
  have hsigM_lt : sigma M_small < 2 * M_small := by
    have hlt1 : p ^ a < sigmaPow p a := sigmaPow_gt_pow ha
    have hlt2 : Q ^ E < sigmaPow Q E := sigmaPow_gt_pow hE
    have hmul : sigma M_small * (p ^ a * Q ^ E) < 2 * M_small * (p ^ a * Q ^ E) := by
      calc sigma M_small * (p ^ a * Q ^ E)
          < sigma M_small * (sigmaPow p a * sigmaPow Q E) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hlt1 hlt2) (sigma_pos hM_pos)
        _ = sigma M_small * sigmaPow p a * sigmaPow Q E := by ac_rfl
        _ = 2 * (M_small * p ^ a * Q ^ E) := hsig_eq
        _ = 2 * M_small * (p ^ a * Q ^ E) := by ac_rfl
    exact Nat.lt_of_mul_lt_mul_right hmul
  -- Q^E ∣ sigma M_small * sigmaPow p a:
  have hQE_dvd : Q ^ E ∣ sigma M_small * sigmaPow p a := by
    have h1 : Q ^ E ∣ sigmaPow Q E * (sigma M_small * sigmaPow p a) :=
      ⟨2 * M_small * p ^ a, by
        calc sigmaPow Q E * (sigma M_small * sigmaPow p a)
            = sigma M_small * sigmaPow p a * sigmaPow Q E := by ac_rfl
          _ = 2 * (M_small * p ^ a * Q ^ E) := hsig_eq
          _ = Q ^ E * (2 * M_small * p ^ a) := by ac_rfl⟩
    exact Nat.Coprime.dvd_of_dvd_mul_left (coprime_prime_pow_sigmaPow hQ E) h1
  rcases hQE_dvd with ⟨W, hW_eq⟩
  have hW_pos : 0 < W := by
    rcases Nat.eq_zero_or_pos W with rfl | hpos
    · have := Nat.mul_pos (sigma_pos hM_pos) (sigmaPow_pos p a); simp at hW_eq; omega
    · exact hpos
  -- Exact identity W * sigmaPow Q E = 2 * M_small * p^a:
  have hW_sigQ : W * sigmaPow Q E = 2 * M_small * p ^ a := by
    have h1 : Q ^ E * (W * sigmaPow Q E) = Q ^ E * (2 * M_small * p ^ a) := by
      calc Q ^ E * (W * sigmaPow Q E) = (Q ^ E * W) * sigmaPow Q E := by ac_rfl
        _ = sigma M_small * sigmaPow p a * sigmaPow Q E := by rw [← hW_eq]
        _ = 2 * (M_small * p ^ a * Q ^ E) := hsig_eq
        _ = Q ^ E * (2 * M_small * p ^ a) := by ac_rfl
    exact Nat.mul_left_cancel hQE_pos h1
  -- Strict bound W * Q^E < 2 * M_small * p^a:
  have hW_QE_lt : W * Q ^ E < 2 * M_small * p ^ a := by
    calc W * Q ^ E < W * sigmaPow Q E := Nat.mul_lt_mul_of_pos_left (sigmaPow_gt_pow hE) hW_pos
      _ = 2 * M_small * p ^ a := hW_sigQ
  -- Let d = vp Q (sigmaPow p a). Write sigmaPow p a = w * Q^d with ¬ Q ∣ w.
  let d := vp Q (sigmaPow p a)
  have hQd_dvd : Q ^ d ∣ sigmaPow p a := vp_pow_dvd hQ (sigmaPow_pos p a)
  have hQd_nd : ¬ Q ^ (d + 1) ∣ sigmaPow p a := vp_not_pow_succ_dvd hQ (sigmaPow_pos p a)
  rcases hQd_dvd with ⟨w, hw_eq⟩
  have hw_pos : 0 < w := by
    rcases Nat.eq_zero_or_pos w with rfl | hpos
    · have := sigmaPow_pos p a; simp at hw_eq; omega
    · exact hpos
  have hQ_nd_w : ¬ Q ∣ w := by
    intro ⟨k, hk⟩; apply hQd_nd
    exact ⟨k, by rw [hw_eq, hk, Nat.pow_succ]; ac_rfl⟩
  -- Check d ≤ E? Wait: if d > E, then Q^E ∣ Q^d ∣ sigmaPow p a, Wait: actually d ≤ E is not even
  -- needed if we handle d ≥ E directly! Check: if d ≥ E, then Q^E ≤ Q^d ≤ sigmaPow p a < (3/2) p^a!
  -- Wait: EVEN BETTER — in Case 0/1/2:
  --   * If d = 0: Q^E ∣ sigma M_small < 2 * M_small => Outcome (1)!
  --   * If E < d: then E + 1 ≤ d, so Q^E < Q^d ≤ sigmaPow p a < 2 * p^a, wait:
  --     Actually if E < d, does Q^E ∣ sigmaPow p a? YES, and then W = sigma M_small * (w * Q^(d - E)) ≥ sigma M_small > M_small
  --     => Q^E < 2 * M_small * p^a / M_small = 2 * p^a? Wait: we STILL want Q^E bounded in terms of M_small or p^a!
  --     Wait: CANNOT HAVE E < d because Q^d ∣ sigmaPow p a ∣ sigma N = 2 * N = 2 * M_small * p^a * Q^E and Q is odd prime coprime to M_small * p^a!
  have hd_le_E : d ≤ E := by
    by_cases hle : d ≤ E
    · exact hle
    · exfalso
      have hQ_nd_2Mpa : ¬ Q ∣ 2 * (M_small * p ^ a) := by
        intro hd
        rcases prime_dvd_mul hQ hd with h2 | hMpa
        · have := Nat.le_of_dvd (by decide : 0 < 2) h2; omega
        · rcases prime_dvd_mul hQ hMpa with hM | hpa
          · have h1 : Q ∣ Nat.gcd M_small (Q ^ E) :=
              Nat.dvd_gcd hM ⟨Q ^ (E - 1), by rw [Nat.mul_comm, ← Nat.pow_succ]; exact congrArg (Q ^ ·) (by omega)⟩
            rw [hcop_MQ] at h1; have := Nat.le_of_dvd (by decide : 0 < 1) h1; omega
          · exact hpQ (prime_dvd_prime_pow hQ hp hpa).symm
      have hQd_dvd_2N : Q ^ d ∣ 2 * (M_small * p ^ a) * Q ^ E := by
        have h1 : Q ^ d ∣ sigma M_small * sigmaPow p a * sigmaPow Q E :=
          Nat.dvd_trans ⟨w, hw_eq⟩ (Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _))
        rw [hsig_eq] at h1
        have h2 : 2 * (M_small * p ^ a * Q ^ E) = 2 * (M_small * p ^ a) * Q ^ E := by ac_rfl
        rwa [h2] at h1
      have hQE1_dvd : Q ^ (E + 1) ∣ 2 * (M_small * p ^ a) * Q ^ E :=
        Nat.dvd_trans ⟨Q ^ (d - (E + 1)), by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]⟩ hQd_dvd_2N
      rw [Nat.pow_succ, Nat.mul_comm (2 * (M_small * p ^ a)) (Q ^ E)] at hQE1_dvd
      have hQ_dvd := (Nat.mul_dvd_mul_iff_left hQE_pos).mp hQE1_dvd
      exact hQ_nd_2Mpa hQ_dvd
  -- Q^(E - d) ∣ sigma M_small:
  have hQEd_dvd : Q ^ (E - d) ∣ sigma M_small := by
    have h1 : Q ^ d * Q ^ (E - d) ∣ sigma M_small * (Q ^ d * w) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' hd_le_E, ← hw_eq]
      exact ⟨W, hW_eq⟩
    have h2 : Q ^ d * Q ^ (E - d) ∣ Q ^ d * (sigma M_small * w) := by
      have : sigma M_small * (Q ^ d * w) = Q ^ d * (sigma M_small * w) := by ac_rfl
      rwa [← this]
    have h3 : Q ^ (E - d) ∣ sigma M_small * w := (Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by omega : 0 < Q))).mp h2
    exact Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.pow_left (E - d) (prime_coprime_of_not_dvd hQ hQ_nd_w)) h3
  -- Case 0: d = 0!
  by_cases hd0 : d = 0
  · left
    rw [hd0, Nat.sub_zero] at hQEd_dvd
    have hQE_lt : Q ^ E < 2 * M_small :=
      Nat.lt_of_le_of_lt (Nat.le_of_dvd (sigma_pos hM_pos) hQEd_dvd) hsigM_lt
    calc N = M_small * p ^ a * Q ^ E := hN
      _ < M_small * p ^ a * (2 * M_small) := Nat.mul_lt_mul_of_pos_left hQE_lt hMpa_pos
      _ = 2 * M_small ^ 2 * p ^ a := by rw [Nat.pow_two]; ac_rfl
  · -- Now d ≥ 1! Write E + 1 = m * d + r with m = (E + 1) / d, r = (E + 1) % d < d.
    have hd1 : 1 ≤ d := by omega
    let m := (E + 1) / d
    let r := (E + 1) % d
    have hdiv_eq : m * d + r = E + 1 := by
      have h := Nat.div_add_mod (E + 1) d
      rw [Nat.mul_comm] at h; exact h
    have hr_lt : r < d := Nat.mod_lt (E + 1) (by omega)
    have hm1 : 1 ≤ m := by
      have hge : d ≤ E + 1 := by omega
      exact Nat.div_pos hge (by omega)
    -- Case 1: m ≥ 3!
    by_cases hm3 : 3 ≤ m
    · right; left
      have h3d : 3 * d ≤ E + 1 := by
        have : 3 * d ≤ m * d := Nat.mul_le_mul_right d hm3
        omega
      have hEd_ge : 2 * E ≤ 3 * (E - d) + 1 := by omega
      have hQEd_lt : Q ^ (E - d) < 2 * M_small :=
        Nat.lt_of_le_of_lt (Nat.le_of_dvd (sigma_pos hM_pos) hQEd_dvd) hsigM_lt
      have hQ2E : Q ^ (2 * E) < 8 * Q * M_small ^ 3 := by
        have h1 : Q ^ (2 * E) ≤ Q ^ (3 * (E - d) + 1) := Nat.pow_le_pow_right (by omega) hEd_ge
        have h2 : Q ^ (3 * (E - d) + 1) = Q * (Q ^ (E - d)) ^ 3 := by
          rw [Nat.pow_succ, Nat.mul_comm 3, Nat.pow_mul, Nat.mul_comm]
        have h3 : (Q ^ (E - d)) ^ 3 < (2 * M_small) ^ 3 := Nat.pow_lt_pow_left hQEd_lt (by decide)
        have h4 : (2 * M_small) ^ 3 = 8 * M_small ^ 3 := by rw [Nat.mul_pow]
        calc Q ^ (2 * E) ≤ Q * (Q ^ (E - d)) ^ 3 := h2 ▸ h1
          _ < Q * (2 * M_small) ^ 3 := Nat.mul_lt_mul_of_pos_left h3 (by omega)
          _ = 8 * Q * M_small ^ 3 := by rw [h4]; ac_rfl
      have hN2 : N ^ 2 = (M_small ^ 2 * (p ^ a) ^ 2) * Q ^ (2 * E) := by
        rw [hN, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul Q E 2, Nat.mul_comm E 2]
      rw [hN2]
      calc (M_small ^ 2 * (p ^ a) ^ 2) * Q ^ (2 * E)
          < (M_small ^ 2 * (p ^ a) ^ 2) * (8 * Q * M_small ^ 3) :=
            Nat.mul_lt_mul_of_pos_left hQ2E (Nat.mul_pos (Nat.pow_pos hM_pos) (Nat.pow_pos hpa_pos))
        _ = 8 * Q * M_small ^ 5 * (p ^ a) ^ 2 := by
            have : M_small ^ 2 * M_small ^ 3 = M_small ^ 5 := (Nat.pow_add M_small 2 3).symm
            calc (M_small ^ 2 * (p ^ a) ^ 2) * (8 * Q * M_small ^ 3)
                = 8 * Q * (M_small ^ 2 * M_small ^ 3) * (p ^ a) ^ 2 := by ac_rfl
              _ = 8 * Q * M_small ^ 5 * (p ^ a) ^ 2 := by rw [this]
    · -- Case 2: m ∈ {1, 2}!
      have hm12 : m = 1 ∨ m = 2 := by omega
      -- Show w ∣ W, p^s ∥ W, gcd(p^s, w) = 1, hence p^s * w ≤ W:
      have hw_dvd_W : w ∣ W := by
        rcases hQEd_dvd with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        have h1 : Q ^ E * W = Q ^ E * (w * t) := by
          calc Q ^ E * W = sigma M_small * sigmaPow p a := hW_eq.symm
            _ = (Q ^ (E - d) * t) * (Q ^ d * w) := by rw [ht, hw_eq]
            _ = (Q ^ d * Q ^ (E - d)) * (w * t) := by ac_rfl
            _ = Q ^ E * (w * t) := by rw [← Nat.pow_add, Nat.add_sub_cancel' hd_le_E]
        exact Nat.mul_left_cancel hQE_pos h1
      let s := vp p W
      have hps_dvd_W : p ^ s ∣ W := vp_pow_dvd hp hW_pos
      have hps_nd_W : ¬ p ^ (s + 1) ∣ W := vp_not_pow_succ_dvd hp hW_pos
      have hp_nd_w : ¬ p ∣ w := fun hd =>
        not_dvd_sigmaPow hp a (by rw [hw_eq]; exact Nat.dvd_trans hd (Nat.dvd_mul_left _ _))
      have hcop_psw : Nat.gcd (p ^ s) w = 1 :=
        Nat.Coprime.pow_left s (prime_coprime_of_not_dvd hp hp_nd_w)
      have hpsw_le_W : p ^ s * w ≤ W :=
        Nat.le_of_dvd hW_pos (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop_psw hps_dvd_W hw_dvd_W)
      have hw_le_W : w ≤ W := Nat.le_of_dvd hW_pos hw_dvd_W
      have hps_le_W : p ^ s ≤ W := Nat.le_of_dvd hW_pos hps_dvd_W
      -- If a ≤ s, then p^a ≤ p^s ≤ W => Q^E < 2 * M_small => Outcome (1)!
      by_cases has : a ≤ s
      · left
        have hpa_le_W : p ^ a ≤ W := Nat.le_trans (Nat.pow_le_pow_right (by omega) has) hps_le_W
        have hQE_lt : Q ^ E < 2 * M_small := by
          have h1 : p ^ a * Q ^ E < p ^ a * (2 * M_small) := by
            calc p ^ a * Q ^ E ≤ W * Q ^ E := Nat.mul_le_mul_right _ hpa_le_W
              _ < 2 * M_small * p ^ a := hW_QE_lt
              _ = p ^ a * (2 * M_small) := by ac_rfl
          exact Nat.lt_of_mul_lt_mul_left h1
        calc N = M_small * p ^ a * Q ^ E := hN
          _ < M_small * p ^ a * (2 * M_small) := Nat.mul_lt_mul_of_pos_left hQE_lt hMpa_pos
          _ = 2 * M_small ^ 2 * p ^ a := by rw [Nat.pow_two]; ac_rfl
      · -- Now s < a, so a - s ≥ 1!
        have hsa : s < a := by omega
        -- Show p^(a - s) ∣ sigmaPow Q E, hence p^(a - s) ∣ Q^(E + 1) - 1!
        have hpas_dvd_sigQ : p ^ (a - s) ∣ sigmaPow Q E := by
          rcases hps_dvd_W with ⟨W', hW'⟩
          have hp_nd_W' : ¬ p ∣ W' := fun ⟨k, hk⟩ => hps_nd_W ⟨k, by rw [hW', hk, Nat.pow_succ]; ac_rfl⟩
          have h1 : p ^ a ∣ p ^ s * (W' * sigmaPow Q E) :=
            ⟨2 * M_small, by rw [← Nat.mul_assoc, ← hW', hW_sigQ]; ac_rfl⟩
          have h2 : p ^ s * p ^ (a - s) ∣ p ^ s * (W' * sigmaPow Q E) := by
            rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]; exact h1
          have h3 : p ^ (a - s) ∣ W' * sigmaPow Q E :=
            (Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by omega : 0 < p))).mp h2
          exact Nat.Coprime.dvd_of_dvd_mul_left
            (Nat.Coprime.pow_left (a - s) (prime_coprime_of_not_dvd hp hp_nd_W')) h3
        let P := p ^ (a - s)
        let U := (p - 1) * w
        let V := Q ^ d
        have hP_pos : 0 < P := Nat.pow_pos (by omega)
        have hU_even : U % 2 = 0 := by
          dsimp [U]; rw [Nat.mul_mod]
          have hpm : (p - 1) % 2 = 0 := by omega
          rw [hpm, Nat.zero_mul]
        have hQr_odd : Q ^ r % 2 = 1 := pow_odd_of_odd hQ_odd r
        -- P ∣ U * V + 1 (since U * V + 1 = p^(a + 1) and a - s ≤ a + 1):
        have hUV1 : U * V + 1 = p ^ (a + 1) := by
          have h := sigmaPow_mul_pred p a (by omega)
          rw [hw_eq] at h
          calc U * V + 1 = (p - 1) * (Q ^ d * w) + 1 := by dsimp [U, V]; ac_rfl
            _ = p ^ (a + 1) := h
        have hP_dvd_UV1 : P ∣ U * V + 1 := by
          rw [hUV1]
          exact ⟨p ^ (a + 1 - (a - s)), by dsimp [P]; rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]⟩
        -- P ∣ Q^(E + 1) - 1 = V^m * Q^r - 1:
        have hVmQr_eq : V ^ m * Q ^ r = Q ^ (E + 1) := by
          dsimp [V]; rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mul_comm d m, hdiv_eq]
        have hP_dvd_QE1 : P ∣ V ^ m * Q ^ r - 1 := by
          rw [hVmQr_eq]
          have h := sigmaPow_mul_pred Q E (by omega)
          have hsub : Q ^ (E + 1) - 1 = (Q - 1) * sigmaPow Q E := by omega
          rw [hsub]
          exact Nat.dvd_trans hpas_dvd_sigQ (Nat.dvd_mul_left _ _)
        -- Also p^a < w * V and 2 * w * V < 3 * p^a:
        have hpa_lt_wV : p ^ a < w * V := by
          have := sigmaPow_gt_pow (p := p) ha
          rw [hw_eq] at this; dsimp [V]; rw [Nat.mul_comm] at this; exact this
        have h2wV_lt_3pa : 2 * (w * V) < 3 * p ^ a := by
          have := two_mul_sigmaPow_lt (e := a) hp3
          rw [hw_eq] at this; dsimp [V]; rw [Nat.mul_comm (Q ^ d) w] at this; exact this
        -- Helper: from p^a < C * p^2 * W^2 (with C ≤ 6), deduce Outcome (3): N^2 < 24 * M_small^4 * yp^3!
        have h_to_outcome3 : ∀ C, C ≤ 6 → p ^ a < C * p ^ 2 * W ^ 2 →
            N ^ 2 < 24 * M_small ^ 4 * (p ^ (a + 1)) ^ 3 := by
          intro C hC hpa_bd
          -- Multiply W^2 * (Q^E)^2 < 4 * M_small^2 * (p^a)^2 with p^a < C * p^2 * W^2:
          have hW2QE2 : W ^ 2 * (Q ^ E) ^ 2 < 4 * M_small ^ 2 * (p ^ a) ^ 2 := by
            have h := Nat.pow_lt_pow_left hW_QE_lt (by decide : 2 ≠ 0)
            rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow] at h
            exact h
          have hmul : (W ^ 2 * (Q ^ E) ^ 2) * p ^ a <
              (4 * M_small ^ 2 * (p ^ a) ^ 2) * (C * p ^ 2 * W ^ 2) :=
            Nat.mul_lt_mul_of_lt_of_lt hW2QE2 hpa_bd
          have hcancel : W ^ 2 * ((Q ^ E) ^ 2 * p ^ a) <
              W ^ 2 * (4 * C * M_small ^ 2 * (p ^ a) ^ 2 * p ^ 2) := by
            calc W ^ 2 * ((Q ^ E) ^ 2 * p ^ a)
                = (W ^ 2 * (Q ^ E) ^ 2) * p ^ a := by ac_rfl
              _ < (4 * M_small ^ 2 * (p ^ a) ^ 2) * (C * p ^ 2 * W ^ 2) := hmul
              _ = W ^ 2 * (4 * C * M_small ^ 2 * (p ^ a) ^ 2 * p ^ 2) := by ac_rfl
          have hQE2pa : (Q ^ E) ^ 2 * p ^ a < 4 * C * M_small ^ 2 * (p ^ a) ^ 2 * p ^ 2 :=
            Nat.lt_of_mul_lt_mul_left hcancel
          have hQE2 : (Q ^ E) ^ 2 < 4 * C * M_small ^ 2 * p ^ a * p ^ 2 := by
            have h1 : p ^ a * (Q ^ E) ^ 2 < p ^ a * (4 * C * M_small ^ 2 * p ^ a * p ^ 2) := by
              calc p ^ a * (Q ^ E) ^ 2 = (Q ^ E) ^ 2 * p ^ a := by ac_rfl
                _ < 4 * C * M_small ^ 2 * (p ^ a) ^ 2 * p ^ 2 := hQE2pa
                _ = p ^ a * (4 * C * M_small ^ 2 * p ^ a * p ^ 2) := by rw [Nat.pow_two (p ^ a)]; ac_rfl
            exact Nat.lt_of_mul_lt_mul_left h1
          have hp_exp : (p ^ a) ^ 3 * p ^ 2 < (p ^ (a + 1)) ^ 3 := by
            have h1 : (p ^ a) ^ 3 * p ^ 2 = p ^ (3 * a + 2) := by
              rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mul_comm a 3]
            have h2 : (p ^ (a + 1)) ^ 3 = p ^ (3 * a + 3) := by
              rw [← Nat.pow_mul]; congr 1; omega
            rw [h1, h2]
            exact Nat.pow_lt_pow_right (by omega) (by omega)
          have hN2 : N ^ 2 = M_small ^ 2 * (p ^ a) ^ 2 * (Q ^ E) ^ 2 := by
            rw [hN, Nat.mul_pow, Nat.mul_pow]
          rw [hN2]
          calc M_small ^ 2 * (p ^ a) ^ 2 * (Q ^ E) ^ 2
              < M_small ^ 2 * (p ^ a) ^ 2 * (4 * C * M_small ^ 2 * p ^ a * p ^ 2) :=
                Nat.mul_lt_mul_of_pos_left hQE2 (Nat.mul_pos (Nat.pow_pos hM_pos) (Nat.pow_pos hpa_pos))
            _ = (4 * C) * (M_small ^ 2 * M_small ^ 2) * ((p ^ a) ^ 3 * p ^ 2) := by
                have : (p ^ a) ^ 2 * p ^ a = (p ^ a) ^ 3 := (Nat.pow_succ (p ^ a) 2).symm
                calc M_small ^ 2 * (p ^ a) ^ 2 * (4 * C * M_small ^ 2 * p ^ a * p ^ 2)
                    = (4 * C) * (M_small ^ 2 * M_small ^ 2) * (((p ^ a) ^ 2 * p ^ a) * p ^ 2) := by ac_rfl
                  _ = (4 * C) * (M_small ^ 2 * M_small ^ 2) * ((p ^ a) ^ 3 * p ^ 2) := by rw [this]
            _ ≤ 24 * M_small ^ 4 * ((p ^ a) ^ 3 * p ^ 2) := by
                have hM4 : M_small ^ 2 * M_small ^ 2 = M_small ^ 4 := (Nat.pow_add M_small 2 2).symm
                rw [hM4]
                exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
            _ < 24 * M_small ^ 4 * (p ^ (a + 1)) ^ 3 :=
                Nat.mul_lt_mul_of_pos_left hp_exp (Nat.mul_pos (by decide) (Nat.pow_pos hM_pos))
        -- Split m = 1 vs m = 2:
        rcases hm12 with hm_eq1 | hm_eq2
        · -- Subcase m = 1!
          rw [hm_eq1, Nat.pow_one] at hP_dvd_QE1
          -- Direct congruence: P ∣ (U + Q^r) * V = (U * V + 1) + (V * Q^r - 1)
          have hP_dvd_dir : P ∣ U + Q ^ r := by
            have h1 : (U + Q ^ r) * V = (U * V + 1) + (V * Q ^ r - 1) := by
              have hge1 : 1 ≤ V * Q ^ r := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
              have hmul : (U + Q ^ r) * V = U * V + V * Q ^ r := by grind
              omega
            have h2 : P ∣ (U + Q ^ r) * V := h1 ▸ Nat.dvd_add hP_dvd_UV1 hP_dvd_QE1
            have hcop_PV : Nat.gcd P V = 1 :=
              Nat.Coprime.pow_left (a - s) (Nat.Coprime.pow_right d (prime_coprime_of_ne hp hQ hpQ))
            exact Nat.Coprime.dvd_of_dvd_mul_right hcop_PV h2
          have hP_le_dir : P ≤ U + Q ^ r :=
            Nat.le_of_dvd (Nat.add_pos_right U (Nat.pow_pos (by omega))) hP_dvd_dir
          by_cases hbr1 : Q ^ r ≤ U
          · -- Branch 2a (m = 1, Q^r ≤ U): P ≤ 2 * U => p^a < 2 * p * W => N < 4 * M_small^2 * yp => Outcome (3)!
            right; right; left
            have hP_le : P ≤ 2 * U := by omega
            have hpa_lt : p ^ a < 2 * p * W := by
              have h1 : p ^ a = p ^ s * P := by
                dsimp [P]; rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
              calc p ^ a = p ^ s * P := h1
                _ ≤ p ^ s * (2 * ((p - 1) * w)) := Nat.mul_le_mul_left _ hP_le
                _ = 2 * (p - 1) * (p ^ s * w) := by ac_rfl
                _ < 2 * p * (p ^ s * w) :=
                  Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (Nat.pow_pos (by omega)) hw_pos)
                _ ≤ 2 * p * W := Nat.mul_le_mul_left _ hpsw_le_W
            have hQE_lt : Q ^ E < 4 * p * M_small := by
              have h1 : W * Q ^ E < W * (4 * p * M_small) := by
                calc W * Q ^ E < 2 * M_small * p ^ a := hW_QE_lt
                  _ < 2 * M_small * (2 * p * W) := Nat.mul_lt_mul_of_pos_left hpa_lt (by omega)
                  _ = W * (4 * p * M_small) := by ac_rfl
              exact Nat.lt_of_mul_lt_mul_left h1
            have hN_lt : N < 4 * M_small ^ 2 * p ^ (a + 1) := by
              calc N = M_small * p ^ a * Q ^ E := hN
                _ < M_small * p ^ a * (4 * p * M_small) := Nat.mul_lt_mul_of_pos_left hQE_lt hMpa_pos
                _ = 4 * M_small ^ 2 * (p ^ a * p) := by rw [Nat.pow_two]; ac_rfl
                _ = 4 * M_small ^ 2 * p ^ (a + 1) := by rw [← Nat.pow_succ]
            have hN2_lt : N ^ 2 < 16 * M_small ^ 4 * (p ^ (a + 1)) ^ 2 := by
              have h := Nat.pow_lt_pow_left hN_lt (by decide : 2 ≠ 0)
              rw [Nat.mul_pow, Nat.mul_pow] at h
              have h4 : 4 ^ 2 = 16 := rfl
              have hM4 : (M_small ^ 2) ^ 2 = M_small ^ 4 := by rw [← Nat.pow_mul]
              rw [h4, hM4] at h; exact h
            have hyp1 : 1 < p ^ (a + 1) := by
              have : 3 ≤ p ^ (a + 1) := Nat.le_trans hp3 (Nat.le_self_pow (by omega) p)
              omega
            calc N ^ 2 < 16 * M_small ^ 4 * (p ^ (a + 1)) ^ 2 := hN2_lt
              _ ≤ 24 * M_small ^ 4 * (p ^ (a + 1)) ^ 2 := by
                  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
              _ < 24 * M_small ^ 4 * (p ^ (a + 1)) ^ 3 := by
                  rw [Nat.pow_succ]
                  have hpos : 0 < 24 * M_small ^ 4 * (p ^ (a + 1)) ^ 2 :=
                    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos hM_pos)) (Nat.pow_pos (by omega))
                  calc 24 * M_small ^ 4 * (p ^ (a + 1)) ^ 2
                      = 24 * M_small ^ 4 * (p ^ (a + 1)) ^ 2 * 1 := (Nat.mul_one _).symm
                    _ < 24 * M_small ^ 4 * (p ^ (a + 1)) ^ 2 * p ^ (a + 1) := Nat.mul_lt_mul_of_pos_left hyp1 hpos
                    _ = 24 * M_small ^ 4 * ((p ^ (a + 1)) ^ 2 * p ^ (a + 1)) := by ac_rfl
          · -- Branch 2c (m = 1, U < Q^r): P < 2 * Q^r AND dual congruence P < U^2 * Q^(d - r)!
            right; right; left
            have hP_lt_2Qr : P < 2 * Q ^ r := by omega
            have hr1 : 1 ≤ r := by
              by_cases hr0 : r = 0
              · exfalso; rw [hr0, Nat.pow_zero] at hbr1
                have hU2 : 2 ≤ U := by
                  dsimp [U]; exact Nat.mul_le_mul (by omega : 2 ≤ p - 1) hw_pos
                omega
              · omega
            -- Dual congruence: P ∣ U^2 * Q^(d - r) - 1!
            have hP_dvd_UV2 : P ∣ U ^ 2 * V ^ 2 - 1 := by
              have hge1 : 1 ≤ U * V := Nat.mul_pos (Nat.mul_pos (by omega) hw_pos) (Nat.pow_pos (by omega))
              have hfac : U ^ 2 * V ^ 2 - 1 = (U * V + 1) * (U * V - 1) := by
                have h1 : (U * V + 1) * (U * V - 1) + 1 = (U * V) * (U * V) := by
                  have hsub : U * V = (U * V - 1) + 1 := (Nat.sub_add_cancel hge1).symm
                  calc (U * V + 1) * (U * V - 1) + 1
                      = (((U * V - 1) + 1) + 1) * (U * V - 1) + 1 := by rw [← hsub]
                    _ = ((U * V - 1) + 1) * ((U * V - 1) + 1) := by grind
                    _ = (U * V) * (U * V) := by rw [← hsub]
                rw [Nat.pow_two, Nat.pow_two]; have : U * U * (V * V) = (U * V) * (U * V) := by ac_rfl
                omega
              rw [hfac]
              exact Nat.dvd_trans hP_dvd_UV1 (Nat.dvd_mul_right _ _)
            have hU2Qdr_gt1 : 1 < U ^ 2 * Q ^ (d - r) := by
              have hU2 : 4 ≤ U ^ 2 := by
                have hU2' : 2 ≤ U := by
                  dsimp [U]; exact Nat.mul_le_mul (by omega : 2 ≤ p - 1) hw_pos
                rw [Nat.pow_two]; exact Nat.mul_le_mul hU2' hU2'
              have hQdr : 3 ≤ Q ^ (d - r) := Nat.le_trans hQ3 (Nat.le_self_pow (by omega) Q)
              have := Nat.mul_le_mul hU2 hQdr
              omega
            have hP_dvd_dual : P ∣ U ^ 2 * Q ^ (d - r) - 1 := by
              have hQrdr : Q ^ (d - r) * Q ^ r = V := by
                dsimp [V]; rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
              have hid : (U ^ 2 * Q ^ (d - r) - 1) * (V * Q ^ r) =
                  (U ^ 2 * V ^ 2 - 1) - (V * Q ^ r - 1) := by
                have h1 : U ^ 2 * Q ^ (d - r) * (V * Q ^ r) = U ^ 2 * V ^ 2 := by
                  rw [Nat.pow_two V]
                  calc U ^ 2 * Q ^ (d - r) * (V * Q ^ r) = U ^ 2 * V * (Q ^ (d - r) * Q ^ r) := by ac_rfl
                    _ = U ^ 2 * V * V := by rw [hQrdr]
                    _ = U ^ 2 * (V * V) := by ac_rfl
                have h2 : (U ^ 2 * Q ^ (d - r) - 1) * (V * Q ^ r) + V * Q ^ r = U ^ 2 * V ^ 2 := by
                  rw [← h1]
                  calc (U ^ 2 * Q ^ (d - r) - 1) * (V * Q ^ r) + V * Q ^ r
                      = (U ^ 2 * Q ^ (d - r) - 1 + 1) * (V * Q ^ r) := by rw [Nat.add_mul, Nat.one_mul]
                    _ = U ^ 2 * Q ^ (d - r) * (V * Q ^ r) := by rw [Nat.sub_add_cancel (by omega)]
                have h3 : 1 ≤ V * Q ^ r := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
                omega
              have hle_sub : V * Q ^ r - 1 ≤ U ^ 2 * V ^ 2 - 1 := by
                have h1 : V * Q ^ r ≤ U ^ 2 * V ^ 2 := by
                  have hQr_le_V : Q ^ r ≤ V := Nat.pow_le_pow_right (by omega) (by omega)
                  have hU2_ge1 : 1 ≤ U ^ 2 := Nat.pow_pos (Nat.mul_pos (by omega) hw_pos)
                  rw [Nat.pow_two V]
                  calc V * Q ^ r ≤ V * V := Nat.mul_le_mul_left V hQr_le_V
                    _ = 1 * (V * V) := (Nat.one_mul _).symm
                    _ ≤ U ^ 2 * (V * V) := Nat.mul_le_mul_right _ hU2_ge1
                omega
              have hdiv_prod : P ∣ (U ^ 2 * Q ^ (d - r) - 1) * (V * Q ^ r) :=
                hid ▸ dvd_sub_of_dvd hle_sub hP_dvd_UV2 hP_dvd_QE1
              have hcop : Nat.gcd P (V * Q ^ r) = 1 :=
                Nat.Coprime.mul_right
                  (Nat.Coprime.pow_left (a - s) (Nat.Coprime.pow_right d (prime_coprime_of_ne hp hQ hpQ)))
                  (Nat.Coprime.pow_left (a - s) (Nat.Coprime.pow_right r (prime_coprime_of_ne hp hQ hpQ)))
              exact Nat.Coprime.dvd_of_dvd_mul_right hcop hdiv_prod
            have hP_lt_dual : P < U ^ 2 * Q ^ (d - r) := by
              have := Nat.le_of_dvd (by omega) hP_dvd_dual
              omega
            -- Multiply P < 2 * Q^r and P < U^2 * Q^(d - r) => P^2 < 2 * U^2 * V => p^a < 3 * p^2 * W^2!
            have hP2_lt : P ^ 2 < 2 * U ^ 2 * V := by
              have hQrdr : Q ^ r * Q ^ (d - r) = V := by
                dsimp [V]; rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
              rw [Nat.pow_two]
              calc P * P < (2 * Q ^ r) * (U ^ 2 * Q ^ (d - r)) :=
                    Nat.mul_lt_mul_of_lt_of_lt hP_lt_2Qr hP_lt_dual
                _ = 2 * U ^ 2 * (Q ^ r * Q ^ (d - r)) := by ac_rfl
                _ = 2 * U ^ 2 * V := by rw [hQrdr]
            have hpa_bd : p ^ a < 3 * p ^ 2 * W ^ 2 := by
              have hpa2 : (p ^ a) ^ 2 = (p ^ s) ^ 2 * P ^ 2 := by
                dsimp [P]; rw [← Nat.mul_pow, ← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
              have hU2_lt : U ^ 2 < p ^ 2 * w ^ 2 := by
                dsimp [U]; rw [Nat.mul_pow]
                exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left (by omega) (by decide)) (Nat.pow_pos hw_pos)
              have h1 : (p ^ a) ^ 2 < (3 * p ^ 2 * W ^ 2) * p ^ a := by
                calc (p ^ a) ^ 2 = (p ^ s) ^ 2 * P ^ 2 := hpa2
                  _ < (p ^ s) ^ 2 * (2 * U ^ 2 * V) := Nat.mul_lt_mul_of_pos_left hP2_lt (Nat.pow_pos (Nat.pow_pos (by omega)))
                  _ < (p ^ s) ^ 2 * (2 * (p ^ 2 * w ^ 2) * V) := by
                      apply Nat.mul_lt_mul_of_pos_left _ (Nat.pow_pos (Nat.pow_pos (by omega)))
                      have h2 : 2 * U ^ 2 < 2 * (p ^ 2 * w ^ 2) := Nat.mul_lt_mul_of_pos_left hU2_lt (by decide)
                      exact Nat.mul_lt_mul_of_pos_right h2 (Nat.pow_pos (by omega))
                  _ = p ^ 2 * ((p ^ s * w) * p ^ s) * (2 * (w * V)) := by rw [Nat.pow_two (p ^ s), Nat.pow_two w]; ac_rfl
                  _ ≤ p ^ 2 * (W * W) * (2 * (w * V)) := by
                      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hpsw_le_W hps_le_W))
                  _ < p ^ 2 * (W * W) * (3 * p ^ a) :=
                      Nat.mul_lt_mul_of_pos_left h2wV_lt_3pa (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.mul_pos hW_pos hW_pos))
                  _ = (3 * p ^ 2 * W ^ 2) * p ^ a := by rw [Nat.pow_two W]; ac_rfl
              rw [Nat.pow_two] at h1
              exact Nat.lt_of_mul_lt_mul_right h1
            exact h_to_outcome3 3 (by decide) hpa_bd
        · -- Subcase m = 2!
          rw [hm_eq2] at hP_dvd_QE1
          -- Direct congruence: P ∣ |U^2 - Q^r| (nonzero by parity!) => P ≤ U^2 + Q^r!
          have hP_dvd_UV2 : P ∣ U ^ 2 * V ^ 2 - 1 := by
            have hge1 : 1 ≤ U * V := Nat.mul_pos (Nat.mul_pos (by omega) hw_pos) (Nat.pow_pos (by omega))
            have hfac : U ^ 2 * V ^ 2 - 1 = (U * V + 1) * (U * V - 1) := by
              have h1 : (U * V + 1) * (U * V - 1) + 1 = (U * V) * (U * V) := by
                have hsub : U * V = (U * V - 1) + 1 := (Nat.sub_add_cancel hge1).symm
                calc (U * V + 1) * (U * V - 1) + 1
                    = (((U * V - 1) + 1) + 1) * (U * V - 1) + 1 := by rw [← hsub]
                  _ = ((U * V - 1) + 1) * ((U * V - 1) + 1) := by grind
                  _ = (U * V) * (U * V) := by rw [← hsub]
              rw [Nat.pow_two, Nat.pow_two]; have : U * U * (V * V) = (U * V) * (U * V) := by ac_rfl
              omega
            rw [hfac]
            exact Nat.dvd_trans hP_dvd_UV1 (Nat.dvd_mul_right _ _)
          have hU2_even : U ^ 2 % 2 = 0 := by rw [Nat.pow_two, Nat.mul_mod, hU_even]
          have hcop_PV2 : Nat.gcd P (V ^ 2) = 1 :=
            Nat.Coprime.pow_left (a - s) (Nat.Coprime.pow_right 2 (Nat.Coprime.pow_right d (prime_coprime_of_ne hp hQ hpQ)))
          have hP_le_dir : P ≤ U ^ 2 + Q ^ r := by
            by_cases hle : Q ^ r ≤ U ^ 2
            · have hpos_diff : 0 < U ^ 2 - Q ^ r := by omega
              have hle_sub : V ^ 2 * Q ^ r - 1 ≤ U ^ 2 * V ^ 2 - 1 := by
                have h1 : V ^ 2 * Q ^ r ≤ U ^ 2 * V ^ 2 := by
                  rw [Nat.mul_comm (V ^ 2)]; exact Nat.mul_le_mul_right _ hle
                omega
              have hid : (U ^ 2 - Q ^ r) * V ^ 2 = (U ^ 2 * V ^ 2 - 1) - (V ^ 2 * Q ^ r - 1) := by
                have h1 : 1 ≤ V ^ 2 * Q ^ r := Nat.mul_pos (Nat.pow_pos (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))
                have h2 : (U ^ 2 - Q ^ r) * V ^ 2 + V ^ 2 * Q ^ r = U ^ 2 * V ^ 2 := by
                  rw [Nat.mul_comm (V ^ 2) (Q ^ r), ← Nat.add_mul, Nat.sub_add_cancel hle]
                omega
              have hdiv := Nat.Coprime.dvd_of_dvd_mul_right hcop_PV2
                (hid ▸ dvd_sub_of_dvd hle_sub hP_dvd_UV2 hP_dvd_QE1)
              have := Nat.le_of_dvd hpos_diff hdiv
              omega
            · have hlt_u : U ^ 2 < Q ^ r := by omega
              have hpos_diff : 0 < Q ^ r - U ^ 2 := by omega
              have hle_sub : U ^ 2 * V ^ 2 - 1 ≤ V ^ 2 * Q ^ r - 1 := by
                have h1 : U ^ 2 * V ^ 2 ≤ V ^ 2 * Q ^ r := by
                  rw [Nat.mul_comm (V ^ 2)]; exact Nat.mul_le_mul_right _ (by omega)
                omega
              have hid : (Q ^ r - U ^ 2) * V ^ 2 = (V ^ 2 * Q ^ r - 1) - (U ^ 2 * V ^ 2 - 1) := by
                have h1 : 1 ≤ U ^ 2 * V ^ 2 := Nat.mul_pos (Nat.pow_pos (Nat.mul_pos (by omega) hw_pos)) (Nat.pow_pos (Nat.pow_pos (by omega)))
                have h2 : (Q ^ r - U ^ 2) * V ^ 2 + U ^ 2 * V ^ 2 = V ^ 2 * Q ^ r := by
                  rw [← Nat.add_mul, Nat.sub_add_cancel (by omega), Nat.mul_comm]
                omega
              have hdiv := Nat.Coprime.dvd_of_dvd_mul_right hcop_PV2
                (hid ▸ dvd_sub_of_dvd hle_sub hP_dvd_QE1 hP_dvd_UV2)
              have := Nat.le_of_dvd hpos_diff hdiv
              omega
          by_cases hbr2 : Q ^ r ≤ U ^ 2
          · -- Branch 2b (m = 2, Q^r ≤ U^2): P ≤ 2 * U^2 => p^a < 2 * p^2 * W^2 => Outcome (3)!
            right; right; left
            have hP_le : P ≤ 2 * U ^ 2 := by omega
            have hpa_bd : p ^ a < 2 * p ^ 2 * W ^ 2 := by
              have h1 : p ^ a = p ^ s * P := by
                dsimp [P]; rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
              have hU2_lt : U ^ 2 < p ^ 2 * w ^ 2 := by
                dsimp [U]; rw [Nat.mul_pow]
                exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left (by omega) (by decide)) (Nat.pow_pos hw_pos)
              calc p ^ a = p ^ s * P := h1
                _ ≤ p ^ s * (2 * U ^ 2) := Nat.mul_le_mul_left _ hP_le
                _ < p ^ s * (2 * (p ^ 2 * w ^ 2)) :=
                  Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hU2_lt (by decide)) (Nat.pow_pos (by omega))
                _ = 2 * p ^ 2 * ((p ^ s * w) * w) := by rw [Nat.pow_two w]; ac_rfl
                _ ≤ 2 * p ^ 2 * (W * W) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hpsw_le_W hw_le_W)
                _ = 2 * p ^ 2 * W ^ 2 := by rw [Nat.pow_two W]
            exact h_to_outcome3 2 (by decide) hpa_bd
          · -- Branch 2d (m = 2, U^2 < Q^r): P < 2 * Q^r => w * V^2 < 4 * Q * M_small => N < 12 * Q * M_small^3!
            right; right; right
            have hP_lt_2Qr : P < 2 * Q ^ r := by omega
            have hpa_lt : p ^ a < 2 * p ^ s * Q ^ r := by
              have h1 : p ^ a = p ^ s * P := by
                dsimp [P]; rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
              calc p ^ a = p ^ s * P := h1
                _ < p ^ s * (2 * Q ^ r) := Nat.mul_lt_mul_of_pos_left hP_lt_2Qr (Nat.pow_pos (by omega))
                _ = 2 * p ^ s * Q ^ r := by ac_rfl
            -- Notice Q * Q^E = Q^(E + 1) = V^2 * Q^r:
            have hQQE : Q * Q ^ E = V ^ 2 * Q ^ r := by
              rw [Nat.mul_comm, ← Nat.pow_succ, ← hVmQr_eq, hm_eq2]
            -- Substitute p^a < 2 * p^s * Q^r into p^s * w * Q^E < 2 * M_small * p^a:
            have hwV2_lt : w * V ^ 2 < 4 * Q * M_small := by
              have h1 : p ^ s * w * Q ^ E < 2 * M_small * p ^ a :=
                Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hpsw_le_W) hW_QE_lt
              have h2 : (p ^ s * Q ^ r) * (w * V ^ 2) < (p ^ s * Q ^ r) * (4 * Q * M_small) := by
                calc (p ^ s * Q ^ r) * (w * V ^ 2)
                    = p ^ s * w * (V ^ 2 * Q ^ r) := by ac_rfl
                  _ = p ^ s * w * (Q * Q ^ E) := by rw [hQQE]
                  _ = Q * (p ^ s * w * Q ^ E) := by ac_rfl
                  _ < Q * (2 * M_small * p ^ a) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
                  _ < Q * (2 * M_small * (2 * p ^ s * Q ^ r)) :=
                      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hpa_lt (by omega)) (by omega)
                  _ = (p ^ s * Q ^ r) * (4 * Q * M_small) := by grind
              exact Nat.lt_of_mul_lt_mul_left h2
            have hpa2_lt : (p ^ a) ^ 2 < w * (4 * Q * M_small) := by
              have h1 : (p ^ a) ^ 2 < (w * V) ^ 2 := Nat.pow_lt_pow_left hpa_lt_wV (by decide : 2 ≠ 0)
              have h2 : (w * V) ^ 2 = w * (w * V ^ 2) := by rw [Nat.mul_pow, Nat.pow_two w]; ac_rfl
              calc (p ^ a) ^ 2 < w * (w * V ^ 2) := h2 ▸ h1
                _ < w * (4 * Q * M_small) := Nat.mul_lt_mul_of_pos_left hwV2_lt hw_pos
            have hQEd_lt : Q ^ (E - d) < 2 * M_small :=
              Nat.lt_of_le_of_lt (Nat.le_of_dvd (sigma_pos hM_pos) hQEd_dvd) hsigM_lt
            have hwQE_lt : w * Q ^ E < 3 * M_small * p ^ a := by
              have hQE_split : Q ^ E = V * Q ^ (E - d) := by
                dsimp [V]; rw [← Nat.pow_add, Nat.add_sub_cancel' hd_le_E]
              have h1 : 2 * (w * Q ^ E) < 2 * (3 * M_small * p ^ a) := by
                calc 2 * (w * Q ^ E) = 2 * (w * (V * Q ^ (E - d))) := by rw [hQE_split]
                  _ = (2 * (w * V)) * Q ^ (E - d) := by ac_rfl
                  _ < (3 * p ^ a) * (2 * M_small) := Nat.mul_lt_mul_of_lt_of_lt h2wV_lt_3pa hQEd_lt
                  _ = 2 * (3 * M_small * p ^ a) := by ac_rfl
              exact Nat.lt_of_mul_lt_mul_left h1
            have hpaQE_lt : p ^ a * Q ^ E < 12 * Q * M_small ^ 2 := by
              have h1 : (w * p ^ a) * (p ^ a * Q ^ E) < (w * p ^ a) * (12 * Q * M_small ^ 2) := by
                calc (w * p ^ a) * (p ^ a * Q ^ E) = (p ^ a) ^ 2 * (w * Q ^ E) := by rw [Nat.pow_two]; ac_rfl
                  _ < (w * (4 * Q * M_small)) * (3 * M_small * p ^ a) := Nat.mul_lt_mul_of_lt_of_lt hpa2_lt hwQE_lt
                  _ = (w * p ^ a) * (12 * Q * M_small ^ 2) := by rw [Nat.pow_two M_small]; grind
              exact Nat.lt_of_mul_lt_mul_left h1
            calc N = M_small * (p ^ a * Q ^ E) := by rw [hN]; ac_rfl
              _ < M_small * (12 * Q * M_small ^ 2) := Nat.mul_lt_mul_of_pos_left hpaQE_lt hM_pos
              _ = 12 * Q * M_small ^ 3 := by
                  have : M_small * M_small ^ 2 = M_small ^ 3 := by rw [Nat.pow_succ M_small 2, Nat.mul_comm]
                  calc M_small * (12 * Q * M_small ^ 2) = 12 * Q * (M_small * M_small ^ 2) := by ac_rfl
                    _ = 12 * Q * M_small ^ 3 := by rw [this]

end DicksonNielsen
