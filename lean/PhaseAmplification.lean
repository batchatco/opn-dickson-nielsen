/-
  PhaseAmplification.lean
  =======================
  Pure Lean 4 (v4.36.0, core + Init only, zero Mathlib) proof of Lemma 1 (Phase Amplification):

    For any integers 1 ≤ A₀ < B₀, m ≥ 1, and 2 ≤ x₁ ≤ x₂ ≤ ... ≤ x_m satisfying
        ∏_{i=1}^{m-1} x_i/(x_i - 1) < B₀ / A₀ ≤ ∏_{i=1}^m x_i/(x_i - 1),
    we have
        A₀ * ∏_{i=1}^m x_i < (A₀ + 1)^(2^m) ≤ B₀^(2^m).

  The proof is 100% pure `Nat` arithmetic (zero `Real`, zero `Rat`, zero logarithms, zero calculus):
    1. Pure-`Nat` weighted AM–GM (`pow_weighted_amgm_nat`): `p^n * ((n+1)*q) ≤ q^(n+1) + n * p^(n+1)`.
    2. Single-factor convexity (`amgm_ratio_pow`): `x * (x*(v-1))^(x-1) ≤ v * (v*(x-1))^(x-1)`.
    3. Division-free multiplicative Abel summation (`mult_abel_core`).
    4. Exact Fermat comparison sequence `v_j = C₀^(2^(j-1)) + 1` (j < m), `v_m = C₀^(2^(m-1))`.
-/

namespace DicksonNielsen

def listProd : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProd xs

def listProdPred : List Nat → Nat
  | [] => 1
  | x :: xs => (x - 1) * listProdPred xs

def Nondecreasing : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a ≤ b ∧ Nondecreasing (b :: rest)

theorem listProd_append (L₁ L₂ : List Nat) :
    listProd (L₁ ++ L₂) = listProd L₁ * listProd L₂ := by
  induction L₁ with
  | nil => simp [listProd]
  | cons a tl ih => simp only [List.cons_append, listProd, ih, Nat.mul_assoc]

theorem listProdPred_append (L₁ L₂ : List Nat) :
    listProdPred (L₁ ++ L₂) = listProdPred L₁ * listProdPred L₂ := by
  induction L₁ with
  | nil => simp [listProdPred]
  | cons a tl ih => simp only [List.cons_append, listProdPred, ih, Nat.mul_assoc]

theorem listProd_pos {L : List Nat} (h : ∀ x ∈ L, 1 ≤ x) : 0 < listProd L := by
  induction L with
  | nil => simp [listProd]
  | cons a tl ih =>
    simp only [listProd]
    exact Nat.mul_pos (by have := h a (List.Mem.head tl); omega)
      (ih fun x hx => h x (List.Mem.tail a hx))

theorem listProdPred_pos {L : List Nat} (h : ∀ x ∈ L, 2 ≤ x) : 0 < listProdPred L := by
  induction L with
  | nil => simp [listProdPred]
  | cons a tl ih =>
    simp only [listProdPred]
    exact Nat.mul_pos (by have := h a (List.Mem.head tl); omega)
      (ih fun x hx => h x (List.Mem.tail a hx))

theorem listProdPred_lt_listProd {L : List Nat} (hne : L ≠ []) (h : ∀ x ∈ L, 2 ≤ x) :
    listProdPred L < listProd L := by
  induction L with
  | nil => exact absurd rfl hne
  | cons a tl ih =>
    have ha : 2 ≤ a := h a (List.Mem.head tl)
    have htl : ∀ x ∈ tl, 2 ≤ x := fun x hx => h x (List.Mem.tail a hx)
    simp only [listProdPred, listProd]
    cases tl with
    | nil => simp [listProdPred, listProd]; omega
    | cons b rest =>
      have h1 : a - 1 < a := by omega
      have h2 := ih (List.cons_ne_nil b rest) htl
      exact Nat.mul_lt_mul_of_lt_of_lt h1 h2

theorem listProdPred_le_listProd {L : List Nat} (h : ∀ x ∈ L, 1 ≤ x) :
    listProdPred L ≤ listProd L := by
  induction L with
  | nil => simp [listProdPred, listProd]
  | cons a tl ih =>
    simp only [listProdPred, listProd]
    exact Nat.mul_le_mul (by omega) (ih fun x hx => h x (List.Mem.tail a hx))

theorem nondecreasing_tail {a : Nat} {tl : List Nat} (h : Nondecreasing (a :: tl)) :
    Nondecreasing tl := by
  cases tl with
  | nil => trivial
  | cons _ _ => exact h.2

theorem nondecreasing_drop {L : List Nat} (h : Nondecreasing L) (k : Nat) :
    Nondecreasing (L.drop k) := by
  induction k generalizing L with
  | zero => simpa using h
  | succ k ih =>
    cases L with
    | nil => simp [Nondecreasing]
    | cons a tl => simpa using ih (nondecreasing_tail h)

theorem lt_of_pow_lt_pow {a b n : Nat} (h : a ^ n < b ^ n) : a < b := by
  by_cases hab : a < b
  · exact hab
  · exfalso
    have hle : b ^ n ≤ a ^ n := Nat.pow_le_pow_left (by omega) n
    omega

/-! =========================================================================
    SECTION 1: PURE-`Nat` WEIGHTED AM–GM & SINGLE-FACTOR CONVEXITY
    ========================================================================= -/

theorem two_mul_le_sq_add_sq (p q : Nat) : 2 * p * q ≤ p * p + q * q := by
  by_cases h : p ≤ q
  · have hq : q = p + (q - p) := (Nat.add_sub_cancel' h).symm
    have hexp : p * p + q * q = 2 * p * q + (q - p) * (q - p) := by
      calc p * p + q * q = p * p + (p + (q - p)) * (p + (q - p)) := by rw [← hq]
        _ = 2 * p * (p + (q - p)) + (q - p) * (q - p) := by grind
        _ = 2 * p * q + (q - p) * (q - p) := by rw [← hq]
    omega
  · have hqp : q ≤ p := by omega
    have hp : p = q + (p - q) := (Nat.add_sub_cancel' hqp).symm
    have hexp : p * p + q * q = 2 * p * q + (p - q) * (p - q) := by
      calc p * p + q * q = (q + (p - q)) * (q + (p - q)) + q * q := by rw [← hp]
        _ = 2 * (q + (p - q)) * q + (p - q) * (p - q) := by grind
        _ = 2 * p * q + (p - q) * (p - q) := by rw [← hp]
    omega

/-- Pure-`Nat` weighted AM–GM: `p^n * ((n + 1) * q) ≤ q^(n + 1) + n * p^(n + 1)`. -/
theorem pow_weighted_amgm_nat (n p q : Nat) :
    p ^ n * ((n + 1) * q) ≤ q ^ (n + 1) + n * p ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : p ^ n * ((n + 1) * q) * q ≤ (q ^ (n + 1) + n * p ^ (n + 1)) * q :=
      Nat.mul_le_mul_right q ih
    have hsq := two_mul_le_sq_add_sq p q
    have h2 : (n + 1) * p ^ n * (2 * p * q) ≤ (n + 1) * p ^ n * (p * p + q * q) :=
      Nat.mul_le_mul_left _ hsq
    have hL : (n + 1) * p ^ n * (2 * p * q) =
        p ^ (n + 1) * ((n + 2) * q) + n * p ^ (n + 1) * q := by
      rw [Nat.pow_succ]; grind
    have hR : (n + 1) * p ^ n * (p * p + q * q) =
        (n + 1) * p ^ (n + 2) + p ^ n * ((n + 1) * q) * q := by
      rw [Nat.pow_succ, Nat.pow_succ]; grind
    have h3 : (q ^ (n + 1) + n * p ^ (n + 1)) * q =
        q ^ (n + 2) + n * p ^ (n + 1) * q := by
      rw [Nat.pow_succ]; grind
    have hnn : n + 1 + 1 = n + 2 := by omega
    rw [hnn]
    omega

/-- Single-factor pure-`Nat` convexity inequality:
    for all `x ≥ 2`, `v ≥ 2`, `x * (x * (v - 1))^(x - 1) ≤ v * (v * (x - 1))^(x - 1)`. -/
theorem amgm_ratio_pow {x v : Nat} (hx : 2 ≤ x) (hv : 2 ≤ v) :
    x * (x * (v - 1)) ^ (x - 1) ≤ v * (v * (x - 1)) ^ (x - 1) := by
  let n := x - 1
  let p := x * (v - 1)
  let q := v * (x - 1)
  have hnq : (n + 1) * q = n * p + x * (x - 1) := by
    have hx1 : n + 1 = x := by omega
    have hv1 : v - 1 + 1 = v := by omega
    dsimp [p, q]
    rw [hx1]
    calc x * (v * (x - 1)) = (x - 1) * (x * (v - 1 + 1)) := by rw [hv1]; ac_rfl
      _ = (x - 1) * (x * (v - 1)) + x * (x - 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_comm (x - 1) x]
  have ham := pow_weighted_amgm_nat n p q
  rw [hnq, Nat.mul_add] at ham
  have hcancel : p ^ n * (x * (x - 1)) ≤ q ^ (n + 1) := by
    have hp1 : p ^ n * (n * p) = n * p ^ (n + 1) := by rw [Nat.pow_succ]; ac_rfl
    rw [hp1] at ham
    omega
  have hqn1 : q ^ (n + 1) = (v * q ^ n) * (x - 1) := by
    rw [Nat.pow_succ]; dsimp [q]; ac_rfl
  rw [hqn1] at hcancel
  have hmul : (x * p ^ n) * (x - 1) ≤ (v * q ^ n) * (x - 1) := by
    calc (x * p ^ n) * (x - 1) = p ^ n * (x * (x - 1)) := by ac_rfl
      _ ≤ (v * q ^ n) * (x - 1) := hcancel
  exact Nat.le_of_mul_le_mul_right hmul (by omega)

/-! =========================================================================
    SECTION 2: DIVISION-FREE MULTIPLICATIVE ABEL SUMMATION IN `Nat`
    ========================================================================= -/

/-- Core multiplicative Abel summation (pure `Nat`, zero division):
    for `x₁ :: xtl` nondecreasing and `v₁ :: vtl` of equal length, with all elements `≥ 2`,
    prefix product domination `P_v * ∏_{i≤k} v_i ≤ P_x * ∏_{i≤k} x_i` (`1 ≤ k < m`),
    and strict full product domination `P_v * ∏ v_i < P_x * ∏ x_i`, we have
    `P_v^(listProdPred xtl) * (listProd (x₁::xtl) * listProdPred (v₁::vtl))^(listProdPred (x₁::xtl))
     < P_x^(listProdPred xtl) * (listProd (v₁::vtl) * listProdPred (x₁::xtl))^(listProdPred (x₁::xtl))`. -/
theorem mult_abel_core : ∀ (xs vs : List Nat) (x₁ v₁ P_x P_v : Nat),
    xs.length = vs.length →
    0 < P_v →
    P_v ≤ P_x →
    2 ≤ x₁ → 2 ≤ v₁ →
    (∀ x ∈ xs, 2 ≤ x) →
    (∀ v ∈ vs, 2 ≤ v) →
    Nondecreasing (x₁ :: xs) →
    (∀ k, 1 ≤ k → k < xs.length + 1 →
      P_v * listProd ((v₁ :: vs).take k) ≤ P_x * listProd ((x₁ :: xs).take k)) →
    P_v * listProd (v₁ :: vs) < P_x * listProd (x₁ :: xs) →
    P_v ^ listProdPred xs *
      (listProd (x₁ :: xs) * listProdPred (v₁ :: vs)) ^ listProdPred (x₁ :: xs) <
    P_x ^ listProdPred xs *
      (listProd (v₁ :: vs) * listProdPred (x₁ :: xs)) ^ listProdPred (x₁ :: xs) := by
  intro xs
  induction xs with
  | nil =>
    intro vs x₁ v₁ P_x P_v hlen hPv_pos _ hx1 hv1 _ _ _ _ hfull
    cases vs with
    | nil =>
      simp only [listProd, listProdPred, Nat.mul_one, Nat.pow_one] at hfull ⊢
      have ham := amgm_ratio_pow hx1 hv1
      have hmul : (P_v * v₁) * (x₁ * (x₁ * (v₁ - 1)) ^ (x₁ - 1)) <
          (P_x * x₁) * (v₁ * (v₁ * (x₁ - 1)) ^ (x₁ - 1)) :=
        Nat.mul_lt_mul_of_lt_of_le hfull ham (Nat.mul_pos (by omega) (Nat.pow_pos (Nat.mul_pos (by omega) (by omega))))
      have hre : (v₁ * x₁) * (P_v * (x₁ * (v₁ - 1)) ^ (x₁ - 1)) <
          (v₁ * x₁) * (P_x * (v₁ * (x₁ - 1)) ^ (x₁ - 1)) := by
        calc (v₁ * x₁) * (P_v * (x₁ * (v₁ - 1)) ^ (x₁ - 1))
            = (P_v * v₁) * (x₁ * (x₁ * (v₁ - 1)) ^ (x₁ - 1)) := by ac_rfl
          _ < (P_x * x₁) * (v₁ * (v₁ * (x₁ - 1)) ^ (x₁ - 1)) := hmul
          _ = (v₁ * x₁) * (P_x * (v₁ * (x₁ - 1)) ^ (x₁ - 1)) := by ac_rfl
      exact Nat.lt_of_mul_lt_mul_left hre
    | cons _ _ => simp at hlen
  | cons x₂ xtl ih =>
    intro vs x₁ v₁ P_x P_v hlen hPv_pos _ hx1 hv1 hx2 hv2 hinc hpref hfull
    cases vs with
    | nil => simp at hlen
    | cons v₂ vtl =>
      have hlen_tl : xtl.length = vtl.length := by simp at hlen; omega
      have hx2_ge : 2 ≤ x₂ := hx2 x₂ (List.Mem.head xtl)
      have hv2_ge : 2 ≤ v₂ := hv2 v₂ (List.Mem.head vtl)
      have hx_xtl : ∀ x ∈ xtl, 2 ≤ x := fun x hx => hx2 x (List.Mem.tail x₂ hx)
      have hv_vtl : ∀ v ∈ vtl, 2 ≤ v := fun v hv => hv2 v (List.Mem.tail v₂ hv)
      have hx1_le_x2 : x₁ ≤ x₂ := hinc.1
      have hinc_tl : Nondecreasing (x₂ :: xtl) := hinc.2
      have hP1_pos : 0 < P_v * v₁ := Nat.mul_pos hPv_pos (by omega)
      have hP1_le : P_v * v₁ ≤ P_x * x₁ := by
        have h1 := hpref 1 (by decide) (by simp)
        simpa [listProd] using h1
      have hpref_tl : ∀ k, 1 ≤ k → k < xtl.length + 1 →
          (P_v * v₁) * listProd ((v₂ :: vtl).take k) ≤
          (P_x * x₁) * listProd ((x₂ :: xtl).take k) := by
        intro k hk1 hklt
        have hk := hpref (k + 1) (by omega) (by simp at hklt ⊢; omega)
        simp only [List.take_succ_cons, listProd] at hk
        calc (P_v * v₁) * listProd ((v₂ :: vtl).take k)
            = P_v * (v₁ * listProd ((v₂ :: vtl).take k)) := by ac_rfl
          _ ≤ P_x * (x₁ * listProd ((x₂ :: xtl).take k)) := hk
          _ = (P_x * x₁) * listProd ((x₂ :: xtl).take k) := by ac_rfl
      have hfull_tl : (P_v * v₁) * listProd (v₂ :: vtl) < (P_x * x₁) * listProd (x₂ :: xtl) := by
        simp only [listProd] at hfull
        calc (P_v * v₁) * listProd (v₂ :: vtl)
            = P_v * (v₁ * listProd (v₂ :: vtl)) := by ac_rfl
          _ < P_x * (x₁ * listProd (x₂ :: xtl)) := hfull
          _ = (P_x * x₁) * listProd (x₂ :: xtl) := by ac_rfl
      have hih := ih vtl x₂ v₂ (P_x * x₁) (P_v * v₁) hlen_tl hP1_pos hP1_le
        hx2_ge hv2_ge hx_xtl hv_vtl hinc_tl hpref_tl hfull_tl
      -- Raise `hih` to power `x₁ - 1 ≥ 1`:
      have hih_pow :
          ((P_v * v₁) ^ listProdPred xtl *
            (listProd (x₂ :: xtl) * listProdPred (v₂ :: vtl)) ^ listProdPred (x₂ :: xtl)) ^ (x₁ - 1) <
          ((P_x * x₁) ^ listProdPred xtl *
            (listProd (v₂ :: vtl) * listProdPred (x₂ :: xtl)) ^ listProdPred (x₂ :: xtl)) ^ (x₁ - 1) :=
        Nat.pow_lt_pow_left hih (by omega)
      rw [Nat.mul_pow ((P_v * v₁) ^ _), Nat.mul_pow ((P_x * x₁) ^ _),
          ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at hih_pow
      -- Let e₁ = listProdPred (x₂ :: xtl) = (x₂ - 1) * listProdPred xtl,
      --     e₂ = (x₁ - 1) * listProdPred xtl, d = (x₂ - x₁) * listProdPred xtl, L = (x₁ - 1) * e₁.
      let e₁ := listProdPred (x₂ :: xtl)
      let e₂ := listProdPred xtl * (x₁ - 1)
      let d := (x₂ - x₁) * listProdPred xtl
      let L := listProdPred (x₁ :: x₂ :: xtl)
      have he_add : e₂ + d = e₁ := by
        dsimp [e₁, e₂, d]; simp only [listProdPred]
        have : (x₁ - 1) + (x₂ - x₁) = x₂ - 1 := by omega
        calc listProdPred xtl * (x₁ - 1) + (x₂ - x₁) * listProdPred xtl
            = ((x₁ - 1) + (x₂ - x₁)) * listProdPred xtl := by grind
          _ = (x₂ - 1) * listProdPred xtl := by rw [this]
      have hL_eq : listProdPred (x₂ :: xtl) * (x₁ - 1) = L := by
        dsimp [L]; simp only [listProdPred]; ac_rfl
      have hd_le : (P_v * v₁) ^ d ≤ (P_x * x₁) ^ d := Nat.pow_le_pow_left hP1_le d
      have hd_pos : 0 < (P_x * x₁) ^ d := Nat.pow_pos (Nat.lt_of_lt_of_le hP1_pos hP1_le)
      -- Multiply `hih_pow` by `(P_v * v₁)^d ≤ (P_x * x₁)^d`:
      have hstep1 :
          (P_v * v₁) ^ e₁ * (listProd (x₂ :: xtl) * listProdPred (v₂ :: vtl)) ^ L <
          (P_x * x₁) ^ e₁ * (listProd (v₂ :: vtl) * listProdPred (x₂ :: xtl)) ^ L := by
        have hmul := Nat.mul_lt_mul_of_lt_of_le hih_pow hd_le hd_pos
        rw [hL_eq] at hmul
        calc (P_v * v₁) ^ e₁ * (listProd (x₂ :: xtl) * listProdPred (v₂ :: vtl)) ^ L
            = (P_v * v₁) ^ (e₂ + d) * (listProd (x₂ :: xtl) * listProdPred (v₂ :: vtl)) ^ L := by rw [he_add]
          _ = ((P_v * v₁) ^ e₂ * (listProd (x₂ :: xtl) * listProdPred (v₂ :: vtl)) ^ L) * (P_v * v₁) ^ d := by
              rw [Nat.pow_add]; ac_rfl
          _ < ((P_x * x₁) ^ e₂ * (listProd (v₂ :: vtl) * listProdPred (x₂ :: xtl)) ^ L) * (P_x * x₁) ^ d := hmul
          _ = (P_x * x₁) ^ (e₂ + d) * (listProd (v₂ :: vtl) * listProdPred (x₂ :: xtl)) ^ L := by
              rw [Nat.pow_add]; ac_rfl
          _ = (P_x * x₁) ^ e₁ * (listProd (v₂ :: vtl) * listProdPred (x₂ :: xtl)) ^ L := by rw [he_add]
      -- Raise `amgm_ratio_pow hx1 hv1` to power `e₁`:
      have ham_e1 : x₁ ^ e₁ * (x₁ * (v₁ - 1)) ^ L ≤ v₁ ^ e₁ * (v₁ * (x₁ - 1)) ^ L := by
        have h := Nat.pow_le_pow_left (amgm_ratio_pow hx1 hv1) e₁
        rw [Nat.mul_pow x₁, Nat.mul_pow v₁, ← Nat.pow_mul, ← Nat.pow_mul] at h
        have hexp : (x₁ - 1) * e₁ = L := by dsimp [L, e₁]; simp only [listProdPred]
        rw [hexp] at h
        exact h
      have ham_pos : 0 < v₁ ^ e₁ * (v₁ * (x₁ - 1)) ^ L :=
        Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (Nat.mul_pos (by omega) (by omega)))
      have hcomb := Nat.mul_lt_mul_of_lt_of_le hstep1 ham_e1 ham_pos
      -- Rewrite LHS and RHS to factor out `(v₁ * x₁)^e₁`:
      have hL_fac :
          (P_v * v₁) ^ e₁ * (listProd (x₂ :: xtl) * listProdPred (v₂ :: vtl)) ^ L *
            (x₁ ^ e₁ * (x₁ * (v₁ - 1)) ^ L) =
          (v₁ * x₁) ^ e₁ *
            (P_v ^ e₁ * (listProd (x₁ :: x₂ :: xtl) * listProdPred (v₁ :: v₂ :: vtl)) ^ L) := by
        simp only [listProd, listProdPred]
        rw [Nat.mul_pow P_v v₁ e₁, Nat.mul_pow v₁ x₁ e₁]
        have h1 : (x₂ * listProd xtl * ((v₂ - 1) * listProdPred vtl)) ^ L * (x₁ * (v₁ - 1)) ^ L =
            (x₁ * (x₂ * listProd xtl) * ((v₁ - 1) * ((v₂ - 1) * listProdPred vtl))) ^ L := by
          rw [← Nat.mul_pow]; congr 1; ac_rfl
        calc P_v ^ e₁ * v₁ ^ e₁ * (x₂ * listProd xtl * ((v₂ - 1) * listProdPred vtl)) ^ L *
              (x₁ ^ e₁ * (x₁ * (v₁ - 1)) ^ L)
            = v₁ ^ e₁ * x₁ ^ e₁ *
                (P_v ^ e₁ * ((x₂ * listProd xtl * ((v₂ - 1) * listProdPred vtl)) ^ L * (x₁ * (v₁ - 1)) ^ L)) := by ac_rfl
          _ = v₁ ^ e₁ * x₁ ^ e₁ *
                (P_v ^ e₁ * (x₁ * (x₂ * listProd xtl) * ((v₁ - 1) * ((v₂ - 1) * listProdPred vtl))) ^ L) := by rw [h1]
      have hR_fac :
          (P_x * x₁) ^ e₁ * (listProd (v₂ :: vtl) * listProdPred (x₂ :: xtl)) ^ L *
            (v₁ ^ e₁ * (v₁ * (x₁ - 1)) ^ L) =
          (v₁ * x₁) ^ e₁ *
            (P_x ^ e₁ * (listProd (v₁ :: v₂ :: vtl) * listProdPred (x₁ :: x₂ :: xtl)) ^ L) := by
        simp only [listProd, listProdPred]
        rw [Nat.mul_pow P_x x₁ e₁, Nat.mul_pow v₁ x₁ e₁]
        have h1 : (v₂ * listProd vtl * ((x₂ - 1) * listProdPred xtl)) ^ L * (v₁ * (x₁ - 1)) ^ L =
            (v₁ * (v₂ * listProd vtl) * ((x₁ - 1) * ((x₂ - 1) * listProdPred xtl))) ^ L := by
          rw [← Nat.mul_pow]; congr 1; ac_rfl
        calc P_x ^ e₁ * x₁ ^ e₁ * (v₂ * listProd vtl * ((x₂ - 1) * listProdPred xtl)) ^ L *
              (v₁ ^ e₁ * (v₁ * (x₁ - 1)) ^ L)
            = v₁ ^ e₁ * x₁ ^ e₁ *
                (P_x ^ e₁ * ((v₂ * listProd vtl * ((x₂ - 1) * listProdPred xtl)) ^ L * (v₁ * (x₁ - 1)) ^ L)) := by ac_rfl
          _ = v₁ ^ e₁ * x₁ ^ e₁ *
                (P_x ^ e₁ * (v₁ * (v₂ * listProd vtl) * ((x₁ - 1) * ((x₂ - 1) * listProdPred xtl))) ^ L) := by rw [h1]
      rw [hL_fac, hR_fac] at hcomb
      exact Nat.lt_of_mul_lt_mul_left hcomb

/-- Top-level pure-`Nat` Karamata product inequality:
    if `xs` is nondecreasing, `xs.length = vs.length ≥ 1`, all elements `≥ 2`,
    all prefix products satisfy `listProd (vs.take k) ≤ listProd (xs.take k)`,
    and `listProd vs < listProd xs`, then `listProd xs * listProdPred vs < listProd vs * listProdPred xs`. -/
theorem karamata_prod_lt {xs vs : List Nat}
    (hlen : xs.length = vs.length) (hne : xs ≠ [])
    (hx2 : ∀ x ∈ xs, 2 ≤ x) (hv2 : ∀ v ∈ vs, 2 ≤ v)
    (hinc : Nondecreasing xs)
    (hpref : ∀ k, 1 ≤ k → k < xs.length → listProd (vs.take k) ≤ listProd (xs.take k))
    (hfull : listProd vs < listProd xs) :
    listProd xs * listProdPred vs < listProd vs * listProdPred xs := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons x₁ xtl =>
    cases vs with
    | nil => simp at hlen
    | cons v₁ vtl =>
      have hcore := mult_abel_core xtl vtl x₁ v₁ 1 1 (by simp at hlen; omega)
        (by decide) (Nat.le_refl 1) (hx2 x₁ (List.Mem.head xtl)) (hv2 v₁ (List.Mem.head vtl))
        (fun x hx => hx2 x (List.Mem.tail x₁ hx)) (fun v hv => hv2 v (List.Mem.tail v₁ hv))
        hinc (fun k hk1 hklt => by
          simp only [Nat.one_mul]
          exact hpref k hk1 (by simp at hklt ⊢; omega))
        (by simpa using hfull)
      simp only [Nat.one_pow, Nat.one_mul] at hcore
      exact lt_of_pow_lt_pow hcore

/-! =========================================================================
    SECTION 3: FERMAT COMPARISON SEQUENCE & LEMMA 1 (PHASE AMPLIFICATION)
    ========================================================================= -/

/-- Prefix of Fermat numbers `[C₀^(2^0) + 1, C₀^(2^1) + 1, ..., C₀^(2^(r-1)) + 1]`. -/
def fermatPrefix (C₀ : Nat) : Nat → List Nat
  | 0 => []
  | r + 1 => fermatPrefix C₀ r ++ [C₀ ^ (2 ^ r) + 1]

/-- Full Fermat comparison sequence of length `r + 1`:
    `[C₀ + 1, C₀^2 + 1, ..., C₀^(2^(r-1)) + 1, C₀^(2^r)]`. -/
def fermatSeq (C₀ r : Nat) : List Nat :=
  fermatPrefix C₀ r ++ [C₀ ^ (2 ^ r)]

theorem fermatPrefix_length (C₀ r : Nat) : (fermatPrefix C₀ r).length = r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [fermatPrefix, ih]

theorem fermatSeq_length (C₀ r : Nat) : (fermatSeq C₀ r).length = r + 1 := by
  simp [fermatSeq, fermatPrefix_length]

theorem fermatPrefix_ge2 {C₀ : Nat} (hC : 2 ≤ C₀) (r : Nat) :
    ∀ v ∈ fermatPrefix C₀ r, 2 ≤ v := by
  induction r with
  | zero => intro v hv; simp [fermatPrefix] at hv
  | succ r ih =>
    intro v hv
    simp only [fermatPrefix, List.mem_append, List.mem_singleton] at hv
    rcases hv with h1 | rfl
    · exact ih v h1
    · have : 1 ≤ C₀ ^ (2 ^ r) := Nat.pow_pos (by omega)
      omega

theorem fermatSeq_ge2 {C₀ : Nat} (hC : 2 ≤ C₀) (r : Nat) :
    ∀ v ∈ fermatSeq C₀ r, 2 ≤ v := by
  intro v hv
  simp only [fermatSeq, List.mem_append, List.mem_singleton] at hv
  rcases hv with h1 | rfl
  · exact fermatPrefix_ge2 hC r v h1
  · have h1 : 1 ≤ 2 ^ r := Nat.pow_pos (by decide)
    exact Nat.le_trans hC (Nat.le_self_pow (by omega) C₀)

theorem fermatPrefix_take {C₀ : Nat} : ∀ (r k : Nat), k ≤ r →
    (fermatPrefix C₀ r).take k = fermatPrefix C₀ k := by
  intro r
  induction r with
  | zero => intro k hk; cases k with | zero => rfl | succ _ => omega
  | succ r ih =>
    intro k hk
    by_cases hkr : k = r + 1
    · subst hkr
      rw [List.take_of_length_le (by rw [fermatPrefix_length]; exact Nat.le_refl _)]
    · have hle : k ≤ r := by omega
      simp only [fermatPrefix]
      rw [List.take_append_of_le_length (by rw [fermatPrefix_length]; exact hle)]
      exact ih k hle

theorem fermatSeq_take {C₀ r k : Nat} (hk : k ≤ r) :
    (fermatSeq C₀ r).take k = fermatPrefix C₀ k := by
  simp only [fermatSeq]
  rw [List.take_append_of_le_length (by rw [fermatPrefix_length]; exact hk)]
  exact fermatPrefix_take r k hk

/-- Telescoping Fermat product identity:
    `(C₀ - 1) * listProd (fermatPrefix C₀ k) + 1 = C₀^(2^k)`. -/
theorem fermatPrefix_prod_id {C₀ : Nat} (hC : 2 ≤ C₀) (k : Nat) :
    (C₀ - 1) * listProd (fermatPrefix C₀ k) + 1 = C₀ ^ (2 ^ k) := by
  induction k with
  | zero => simp [fermatPrefix, listProd]; omega
  | succ k ih =>
    simp only [fermatPrefix, listProd_append, listProd, Nat.mul_one]
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    have hsq : C₀ ^ (2 ^ (k + 1)) = C₀ ^ (2 ^ k) * C₀ ^ (2 ^ k) := by rw [hpow, Nat.pow_add]
    have hpos : 1 ≤ C₀ ^ (2 ^ k) := Nat.pow_pos (by omega)
    let P := (C₀ - 1) * listProd (fermatPrefix C₀ k)
    have hP : P + 1 = C₀ ^ (2 ^ k) := ih
    have hmul : P * (C₀ ^ (2 ^ k) + 1) + 1 = C₀ ^ (2 ^ k) * C₀ ^ (2 ^ k) := by
      have h1 : P * (C₀ ^ (2 ^ k) + 1) + 1 = P * (P + 2) + 1 := by rw [← hP]
      have h2 : (P + 1) * (P + 1) = P * (P + 2) + 1 := by grind
      rw [h1, ← h2, hP]
    rw [hsq]
    calc (C₀ - 1) * (listProd (fermatPrefix C₀ k) * (C₀ ^ (2 ^ k) + 1)) + 1
        = P * (C₀ ^ (2 ^ k) + 1) + 1 := by dsimp [P]; ac_rfl
      _ = C₀ ^ (2 ^ k) * C₀ ^ (2 ^ k) := hmul

/-- Product of predecessors in `fermatPrefix`:
    `listProdPred (fermatPrefix C₀ k) * C₀ = C₀^(2^k)`. -/
theorem fermatPrefix_pred_id {C₀ : Nat} (k : Nat) :
    listProdPred (fermatPrefix C₀ k) * C₀ = C₀ ^ (2 ^ k) := by
  induction k with
  | zero => simp [fermatPrefix, listProdPred]
  | succ k ih =>
    simp only [fermatPrefix, listProdPred_append, listProdPred, Nat.mul_one, Nat.add_sub_cancel]
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    rw [hpow, Nat.pow_add]
    calc listProdPred (fermatPrefix C₀ k) * C₀ ^ (2 ^ k) * C₀
        = (listProdPred (fermatPrefix C₀ k) * C₀) * C₀ ^ (2 ^ k) := by ac_rfl
      _ = C₀ ^ (2 ^ k) * C₀ ^ (2 ^ k) := by rw [ih]

/-- Full Fermat ratio identity:
    `C₀ * listProdPred (fermatSeq C₀ r) = (C₀ - 1) * listProd (fermatSeq C₀ r)`. -/
theorem fermatSeq_ratio_id {C₀ : Nat} (hC : 2 ≤ C₀) (r : Nat) :
    C₀ * listProdPred (fermatSeq C₀ r) = (C₀ - 1) * listProd (fermatSeq C₀ r) := by
  simp only [fermatSeq, listProd_append, listProdPred_append, listProd, listProdPred, Nat.mul_one]
  have h1 := fermatPrefix_prod_id hC r
  have h2 := fermatPrefix_pred_id (C₀ := C₀) r
  have hsub : (C₀ - 1) * listProd (fermatPrefix C₀ r) = C₀ ^ (2 ^ r) - 1 := by omega
  calc C₀ * (listProdPred (fermatPrefix C₀ r) * (C₀ ^ (2 ^ r) - 1))
      = (listProdPred (fermatPrefix C₀ r) * C₀) * (C₀ ^ (2 ^ r) - 1) := by ac_rfl
    _ = C₀ ^ (2 ^ r) * (C₀ ^ (2 ^ r) - 1) := by rw [h2]
    _ = (C₀ ^ (2 ^ r) - 1) * C₀ ^ (2 ^ r) := by rw [Nat.mul_comm]
    _ = ((C₀ - 1) * listProd (fermatPrefix C₀ r)) * C₀ ^ (2 ^ r) := by rw [← hsub]
    _ = (C₀ - 1) * (listProd (fermatPrefix C₀ r) * C₀ ^ (2 ^ r)) := by ac_rfl

/-- Full Fermat product bound: `(C₀ - 1) * listProd (fermatSeq C₀ r) < C₀^(2^(r + 1))`. -/
theorem fermatSeq_prod_lt {C₀ : Nat} (hC : 2 ≤ C₀) (r : Nat) :
    (C₀ - 1) * listProd (fermatSeq C₀ r) < C₀ ^ (2 ^ (r + 1)) := by
  simp only [fermatSeq, listProd_append, listProd, Nat.mul_one]
  have h1 := fermatPrefix_prod_id hC r
  have hlt : (C₀ - 1) * listProd (fermatPrefix C₀ r) < C₀ ^ (2 ^ r) := by omega
  have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [Nat.pow_succ]; omega
  rw [hpow, Nat.pow_add]
  calc (C₀ - 1) * (listProd (fermatPrefix C₀ r) * C₀ ^ (2 ^ r))
      = ((C₀ - 1) * listProd (fermatPrefix C₀ r)) * C₀ ^ (2 ^ r) := by ac_rfl
    _ < C₀ ^ (2 ^ r) * C₀ ^ (2 ^ r) := Nat.mul_lt_mul_of_pos_right hlt (Nat.pow_pos (by omega))

/-- **Lemma 1 (Universal Phase Amplification):**
    For any integers `1 ≤ A₀ < B₀` and nonempty nondecreasing list `xs` of integers `≥ 2`
    satisfying `A₀ * ∏_{i < m} x_i < B₀ * ∏_{i < m} (x_i - 1)` and
    `B₀ * ∏_{i ≤ m} (x_i - 1) ≤ A₀ * ∏_{i ≤ m} x_i`, we have
    `A₀ * listProd xs < (A₀ + 1) ^ (2 ^ xs.length)`. -/
theorem phase_amplification : ∀ (m : Nat) {A₀ B₀ : Nat} {xs : List Nat},
    xs.length = m →
    1 ≤ m →
    1 ≤ A₀ →
    A₀ < B₀ →
    (∀ x ∈ xs, 2 ≤ x) →
    Nondecreasing xs →
    A₀ * listProd (xs.take (m - 1)) < B₀ * listProdPred (xs.take (m - 1)) →
    B₀ * listProdPred xs ≤ A₀ * listProd xs →
    A₀ * listProd xs < (A₀ + 1) ^ (2 ^ m) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro A₀ B₀ xs hlen hm1 hA₀ hAB hx2 hinc hpref hfull
    let C₀ := A₀ + 1
    have hC₀_ge2 : 2 ≤ C₀ := by omega
    have hC₀_le_B : C₀ ≤ B₀ := by omega
    -- Base case m = 1:
    by_cases hm_eq1 : m = 1
    · subst hm_eq1
      cases xs with
      | nil => simp at hlen
      | cons x₁ tl =>
        cases tl with
        | nil =>
          simp only [listProd, listProdPred, Nat.mul_one] at hfull ⊢
          have hx1 : 2 ≤ x₁ := hx2 x₁ (List.Mem.head [])
          -- C₀ * (x₁ - 1) ≤ B₀ * (x₁ - 1) ≤ A₀ * x₁ => x₁ ≤ C₀!
          have h1 : (A₀ + 1) * (x₁ - 1) ≤ A₀ * x₁ :=
            Nat.le_trans (Nat.mul_le_mul_right (x₁ - 1) hC₀_le_B) hfull
          have hx1_le : x₁ ≤ A₀ + 1 := by
            have h2 : (A₀ + 1) * (x₁ - 1) + (A₀ + 1) = (A₀ + 1) * x₁ := by
              calc (A₀ + 1) * (x₁ - 1) + (A₀ + 1) = (A₀ + 1) * (x₁ - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
                _ = (A₀ + 1) * x₁ := by rw [Nat.sub_add_cancel (by omega)]
            have h3 : (A₀ + 1) * x₁ = A₀ * x₁ + x₁ := by rw [Nat.add_mul, Nat.one_mul]
            omega
          have hpow2 : (A₀ + 1) ^ (2 ^ 1) = (A₀ + 1) * (A₀ + 1) := by
            simp [Nat.pow_succ]
          rw [hpow2]
          exact Nat.mul_lt_mul_of_lt_of_le (by omega : A₀ < A₀ + 1) hx1_le (by omega)
        | cons _ _ => simp at hlen
    · -- Inductive step m ≥ 2: write m = r + 1 with r ≥ 1!
      have hm2 : 2 ≤ m := by omega
      let r := m - 1
      have hr1 : 1 ≤ r := by omega
      have hmr : m = r + 1 := by omega
      by_cases hgoal : A₀ * listProd xs < C₀ ^ (2 ^ m)
      · exact hgoal
      · exfalso
        have hge : C₀ ^ (2 ^ m) ≤ A₀ * listProd xs := by omega
        let vs := fermatSeq C₀ r
        have hvs_len : xs.length = vs.length := by rw [hlen, hmr, fermatSeq_length]
        have hvs_ge2 : ∀ v ∈ vs, 2 ≤ v := fermatSeq_ge2 hC₀_ge2 r
        have hvs_prod_lt : A₀ * listProd vs < C₀ ^ (2 ^ m) := by
          have h := fermatSeq_prod_lt hC₀_ge2 r
          have hsub : C₀ - 1 = A₀ := by omega
          rw [hsub, ← hmr] at h
          exact h
        have hvs_lt_xs : listProd vs < listProd xs :=
          Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le hvs_prod_lt hge)
        -- Split on whether there exists 1 ≤ k < m with listProd (xs.take k) < listProd (vs.take k):
        by_cases hex : ∃ k, 1 ≤ k ∧ k < m ∧ listProd (xs.take k) < listProd (vs.take k)
        · -- Case 2: Induction hypothesis on suffix `xs.drop k`!
          rcases hex with ⟨k, hk1, hkm, hlt_k⟩
          let A_k := A₀ * listProd (xs.take k)
          let B_k := B₀ * listProdPred (xs.take k)
          have hxs_split : xs.take k ++ xs.drop k = xs := List.take_append_drop k xs
          have htake_ge2 : ∀ x ∈ xs.take k, 2 ≤ x := fun x hx =>
            hx2 x (hxs_split ▸ List.mem_append_left _ hx)
          have hdrop_ge2 : ∀ x ∈ xs.drop k, 2 ≤ x := fun x hx =>
            hx2 x (hxs_split ▸ List.mem_append_right _ hx)
          have hAk_pos : 1 ≤ A_k :=
            Nat.mul_pos hA₀ (listProd_pos (fun x hx => by have := htake_ge2 x hx; omega))
          -- Show A_k < B_k from hpref (since k ≤ m - 1):
          have hAk_lt_Bk : A_k < B_k := by
            have hk_le : k ≤ m - 1 := by omega
            have hmid : xs.take k ++ (xs.take (m - 1)).drop k = xs.take (m - 1) := by
              have h1 : (xs.take (m - 1)).take k = xs.take k := by
                rw [List.take_take, Nat.min_eq_left hk_le]
              rw [← h1, List.take_append_drop]
            have hmid_ge2 : ∀ x ∈ (xs.take (m - 1)).drop k, 2 ≤ x := fun x hx =>
              hx2 x (List.mem_of_mem_take (List.mem_of_mem_drop hx))
            have hle_mid := listProdPred_le_listProd (fun x hx => by have := hmid_ge2 x hx; omega)
            have hmul : A_k * listProdPred ((xs.take (m - 1)).drop k) <
                B_k * listProdPred ((xs.take (m - 1)).drop k) := by
              have h1 : A_k * listProdPred ((xs.take (m - 1)).drop k) ≤
                  A_k * listProd ((xs.take (m - 1)).drop k) := Nat.mul_le_mul_left A_k hle_mid
              have h2 : A_k * listProd ((xs.take (m - 1)).drop k) = A₀ * listProd (xs.take (m - 1)) := by
                dsimp [A_k]; rw [Nat.mul_assoc, ← listProd_append, hmid]
              have h3 : B_k * listProdPred ((xs.take (m - 1)).drop k) = B₀ * listProdPred (xs.take (m - 1)) := by
                dsimp [B_k]; rw [Nat.mul_assoc, ← listProdPred_append, hmid]
              omega
            exact Nat.lt_of_mul_lt_mul_right hmul
          -- Bound A_k + 1 ≤ C₀^(2^k):
          have hAk_lt_C : A_k + 1 ≤ C₀ ^ (2 ^ k) := by
            have hvk : vs.take k = fermatPrefix C₀ k := fermatSeq_take (by omega)
            rw [hvk] at hlt_k
            have hfid := fermatPrefix_prod_id hC₀_ge2 k
            have hsub : C₀ - 1 = A₀ := by omega
            rw [hsub] at hfid
            have h1 : A_k < A₀ * listProd (fermatPrefix C₀ k) :=
              Nat.mul_lt_mul_of_pos_left hlt_k hA₀
            omega
          -- Apply induction hypothesis to suffix `xs.drop k` of length `m - k`:
          have hdrop_len : (xs.drop k).length = m - k := by simp [hlen]
          have hdrop_pref :
              A_k * listProd ((xs.drop k).take (m - k - 1)) <
              B_k * listProdPred ((xs.drop k).take (m - k - 1)) := by
            have hcat : xs.take k ++ (xs.drop k).take (m - k - 1) = xs.take (m - 1) := by
              have h1 : (xs.drop k).take (m - k - 1) = (xs.take (m - 1)).drop k := by
                have hsub : m - k - 1 = m - 1 - k := by omega
                rw [hsub, List.drop_take]
              rw [h1]
              have h2 : (xs.take (m - 1)).take k = xs.take k := by
                rw [List.take_take, Nat.min_eq_left (by omega)]
              rw [← h2, List.take_append_drop]
            calc A_k * listProd ((xs.drop k).take (m - k - 1))
                = A₀ * (listProd (xs.take k) * listProd ((xs.drop k).take (m - k - 1))) := by dsimp [A_k]; ac_rfl
              _ = A₀ * listProd (xs.take (m - 1)) := by rw [← listProd_append, hcat]
              _ < B₀ * listProdPred (xs.take (m - 1)) := hpref
              _ = B₀ * (listProdPred (xs.take k) * listProdPred ((xs.drop k).take (m - k - 1))) := by
                  rw [← hcat, listProdPred_append]
              _ = B_k * listProdPred ((xs.drop k).take (m - k - 1)) := by dsimp [B_k]; ac_rfl
          have hdrop_full :
              B_k * listProdPred (xs.drop k) ≤ A_k * listProd (xs.drop k) := by
            calc B_k * listProdPred (xs.drop k)
                = B₀ * (listProdPred (xs.take k) * listProdPred (xs.drop k)) := by dsimp [B_k]; ac_rfl
              _ = B₀ * listProdPred xs := by rw [← listProdPred_append, hxs_split]
              _ ≤ A₀ * listProd xs := hfull
              _ = A₀ * listProd (xs.take k ++ xs.drop k) := by rw [hxs_split]
              _ = A₀ * (listProd (xs.take k) * listProd (xs.drop k)) := by rw [listProd_append]
              _ = A_k * listProd (xs.drop k) := by dsimp [A_k]; ac_rfl
          have hih_drop := ih (m - k) (by omega) hdrop_len (by omega) hAk_pos hAk_lt_Bk
            hdrop_ge2 (nondecreasing_drop hinc k) hdrop_pref hdrop_full
          have hcomb : A₀ * listProd xs < C₀ ^ (2 ^ m) := by
            have hprod : A₀ * listProd xs = A_k * listProd (xs.drop k) := by
              dsimp [A_k]; rw [Nat.mul_assoc, ← listProd_append, hxs_split]
            rw [hprod]
            calc A_k * listProd (xs.drop k)
                < (A_k + 1) ^ (2 ^ (m - k)) := hih_drop
              _ ≤ (C₀ ^ (2 ^ k)) ^ (2 ^ (m - k)) := Nat.pow_le_pow_left hAk_lt_C _
              _ = C₀ ^ (2 ^ k * 2 ^ (m - k)) := (Nat.pow_mul C₀ _ _).symm
              _ = C₀ ^ (2 ^ m) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
          omega
        · -- Case 1: Every prefix `1 ≤ k < m` has `listProd (vs.take k) ≤ listProd (xs.take k)`!
          have hall_pref : ∀ k, 1 ≤ k → k < xs.length →
              listProd (vs.take k) ≤ listProd (xs.take k) := by
            intro k hk1 hklt
            rw [hlen] at hklt
            by_cases hle : listProd (vs.take k) ≤ listProd (xs.take k)
            · exact hle
            · exfalso; exact hex ⟨k, hk1, hklt, by omega⟩
          have hxs_ne : xs ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
          have hkar := karamata_prod_lt hvs_len hxs_ne hx2 hvs_ge2 hinc hall_pref hvs_lt_xs
          -- Multiply `hkar` by `A₀` and compare with `fermatSeq_ratio_id`:
          have hrat := fermatSeq_ratio_id hC₀_ge2 r
          have hsub : C₀ - 1 = A₀ := by omega
          rw [hsub] at hrat
          have hvs_pos : 0 < listProd vs := listProd_pos (fun v hv => by have := hvs_ge2 v hv; omega)
          have hmul1 : (A₀ * listProd xs) * listProdPred vs < (A₀ * listProd vs) * listProdPred xs := by
            calc (A₀ * listProd xs) * listProdPred vs
                = A₀ * (listProd xs * listProdPred vs) := by ac_rfl
              _ < A₀ * (listProd vs * listProdPred xs) := Nat.mul_lt_mul_of_pos_left hkar hA₀
              _ = (A₀ * listProd vs) * listProdPred xs := by ac_rfl
          rw [← hrat] at hmul1
          have hmul2 : (C₀ * listProdPred xs) * listProdPred vs ≤
              (A₀ * listProd xs) * listProdPred vs := by
            have h1 : C₀ * listProdPred xs ≤ A₀ * listProd xs :=
              Nat.le_trans (Nat.mul_le_mul_right _ hC₀_le_B) hfull
            exact Nat.mul_le_mul_right _ h1
          have hcontra : (C₀ * listProdPred vs) * listProdPred xs <
              (C₀ * listProdPred vs) * listProdPred xs := by
            calc (C₀ * listProdPred vs) * listProdPred xs
                = (C₀ * listProdPred xs) * listProdPred vs := by ac_rfl
              _ ≤ (A₀ * listProd xs) * listProdPred vs := hmul2
              _ < (C₀ * listProdPred vs) * listProdPred xs := hmul1
          exact Nat.lt_irrefl _ hcontra

/-- Corollary: `A₀ * listProd xs < B₀ ^ (2 ^ xs.length)`. -/
theorem phase_amplification_le_B {A₀ B₀ : Nat} {xs : List Nat}
    (hne : xs ≠ []) (hA₀ : 1 ≤ A₀) (hAB : A₀ < B₀)
    (hx2 : ∀ x ∈ xs, 2 ≤ x) (hinc : Nondecreasing xs)
    (hpref : A₀ * listProd (xs.take (xs.length - 1)) < B₀ * listProdPred (xs.take (xs.length - 1)))
    (hfull : B₀ * listProdPred xs ≤ A₀ * listProd xs) :
    A₀ * listProd xs < B₀ ^ (2 ^ xs.length) := by
  have hm1 : 1 ≤ xs.length := by cases xs with | nil => exact absurd rfl hne | cons _ _ => simp
  have h1 := phase_amplification xs.length rfl hm1 hA₀ hAB hx2 hinc hpref hfull
  exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_left (by omega) _)

end DicksonNielsen
