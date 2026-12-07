/-
  Foundation.lean
  ===============
  Pure Lean 4 (v4.36.0, core + Init only, zero external dependencies) number-theoretic
  foundation for the unconditional Dickson–Nielsen 7/8 upper bound:
    `IsOddPerfect N → N < 2 ^ (7 * 2 ^ (2 * omega N - 3))` (equivalently `N ^ 8 < 2 ^ (7 * 4 ^ omega N)`).

  Provides from literal arithmetic definitions:
    - `IsPrime`, `sigma`, `sigmaPow`, `IsOddPerfect`
    - Multiplicativity of `sigma` (`sigma_mul_coprime`) and `sigma (p ^ e) = sigmaPow p e`
    - Canonical sorted prime factorization `primeFactors`, `omega`, `vp`, `blockProd`
    - Fundamental theorem of arithmetic (`eq_blockProd_primeFactors`)
    - Euler's theorem for odd perfect numbers (`euler_odd_perfect`)
    - Unconditional `3 ≤ omega N` (`omega_ge_three`)
-/

namespace DicksonNielsen

/-! =========================================================================
    SECTION 1: PRIMES, DIVISOR SUMS, AND BASIC ARITHMETIC
    ========================================================================= -/

def IsPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

def divs (n : Nat) : List Nat :=
  (List.range (n + 1)).filter (fun d => d ≥ 1 && n % d == 0)

/-- Sum of positive divisors of `n`. -/
def sigma (n : Nat) : Nat :=
  listSum (divs n)

/-- Odd perfect number predicate. -/
def IsOddPerfect (N : Nat) : Prop :=
  0 < N ∧ N % 2 = 1 ∧ sigma N = 2 * N

/-- Geometric sum `1 + p + p^2 + ... + p^e`. -/
def sigmaPow (p : Nat) : Nat → Nat
  | 0 => 1
  | e + 1 => sigmaPow p e + p ^ (e + 1)

theorem sigmaPow_zero (p : Nat) : sigmaPow p 0 = 1 := rfl
theorem sigmaPow_succ (p e : Nat) : sigmaPow p (e + 1) = sigmaPow p e + p ^ (e + 1) := rfl
theorem sigmaPow_one (p : Nat) : sigmaPow p 1 = 1 + p := by simp [sigmaPow]

theorem sigmaPow_pos (p e : Nat) : 0 < sigmaPow p e := by
  induction e with
  | zero => simp [sigmaPow]
  | succ e ih => rw [sigmaPow_succ]; omega

theorem sigmaPow_ge_pow (p e : Nat) : p ^ e ≤ sigmaPow p e := by
  cases e with
  | zero => simp [sigmaPow]
  | succ e => rw [sigmaPow_succ]; omega

theorem sigmaPow_gt_pow {p e : Nat} (he : 1 ≤ e) : p ^ e < sigmaPow p e := by
  cases e with
  | zero => omega
  | succ e =>
    rw [sigmaPow_succ]
    have := sigmaPow_pos p e
    omega

theorem sigmaPow_mul_pred (p e : Nat) (hp : 1 ≤ p) :
    (p - 1) * sigmaPow p e + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [sigmaPow]; omega
  | succ e ih =>
    rw [sigmaPow_succ, Nat.mul_add]
    have hp1 : p * p ^ (e + 1) = p ^ (e + 1 + 1) := by rw [Nat.mul_comm, ← Nat.pow_succ]
    have hp2 : (p - 1) * p ^ (e + 1) + p ^ (e + 1) = p * p ^ (e + 1) := by
      have : (p - 1 + 1) * p ^ (e + 1) = p * p ^ (e + 1) := by rw [Nat.sub_add_cancel hp]
      rw [Nat.add_mul, Nat.one_mul] at this
      exact this
    omega

theorem sigmaPow_lt_ratio {p e : Nat} (hp : 2 ≤ p) :
    sigmaPow p e * (p - 1) < p ^ e * p := by
  have h1 := sigmaPow_mul_pred p e (by omega)
  have h2 : p ^ (e + 1) = p ^ e * p := Nat.pow_succ p e
  rw [Nat.mul_comm] at h1
  omega

theorem two_mul_sigmaPow_lt {p e : Nat} (hp : 3 ≤ p) :
    2 * sigmaPow p e < 3 * p ^ e := by
  have h1 := sigmaPow_mul_pred p e (by omega)
  have h3 : (p - 1) * sigmaPow p e < p * p ^ e := by
    have hp1 : p ^ (e + 1) = p * p ^ e := by rw [Nat.pow_succ, Nat.mul_comm]
    omega
  have h4 : 2 * p ≤ 3 * (p - 1) := by omega
  have h5 : (p - 1) * (2 * sigmaPow p e) < (p - 1) * (3 * p ^ e) := by
    calc (p - 1) * (2 * sigmaPow p e)
        = 2 * ((p - 1) * sigmaPow p e) := by rw [Nat.mul_left_comm]
      _ < 2 * (p * p ^ e) := Nat.mul_lt_mul_of_pos_left h3 (by omega)
      _ = (2 * p) * p ^ e := by rw [Nat.mul_assoc]
      _ ≤ (3 * (p - 1)) * p ^ e := Nat.mul_le_mul_right _ h4
      _ = (p - 1) * (3 * p ^ e) := by rw [Nat.mul_left_comm, Nat.mul_assoc]
  exact Nat.lt_of_mul_lt_mul_left h5

theorem exists_prime_dvd {n : Nat} (hn : 2 ≤ n) : ∃ p, IsPrime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hp : IsPrime n
    · exact ⟨n, hp, Nat.dvd_refl n⟩
    · unfold IsPrime at hp
      have hex : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        apply Classical.byContradiction
        intro hno
        apply hp
        refine ⟨hn, fun d hd => ?_⟩
        by_cases h1 : d = 1
        · exact Or.inl h1
        · by_cases h2 : d = n
          · exact Or.inr h2
          · exact absurd ⟨d, hd, h1, h2⟩ hno
      rcases hex with ⟨d, hd, hd1, hdn⟩
      have hd_pos : 0 < d := by
        rcases Nat.eq_zero_or_pos d with rfl | h0
        · rcases hd with ⟨k, hk⟩; simp at hk; omega
        · exact h0
      have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hd
      rcases ih d (by omega) (by omega) with ⟨p, hpp, hpd⟩
      exact ⟨p, hpp, Nat.dvd_trans hpd hd⟩

theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  rcases hp.2 _ (Nat.gcd_dvd_left p a) with h1 | hp'
  · right; exact Nat.Coprime.dvd_of_dvd_mul_left h1 h
  · left; rw [← hp']; exact Nat.gcd_dvd_right p a

theorem prime_dvd_prime {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hd : p ∣ q) : p = q := by
  rcases hq.2 p hd with h1 | h2
  · have := hp.1; omega
  · exact h2

theorem prime_dvd_prime_pow {p q e : Nat} (hp : IsPrime p) (hq : IsPrime q) (hd : p ∣ q ^ e) :
    p = q := by
  induction e with
  | zero =>
    rw [Nat.pow_zero] at hd
    have := Nat.le_of_dvd (by decide : 0 < 1) hd; have := hp.1; omega
  | succ k ih =>
    rw [Nat.pow_succ] at hd
    rcases prime_dvd_mul hp hd with h1 | h2
    · exact ih h1
    · exact prime_dvd_prime hp hq h2

theorem prime_coprime_of_ne {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q) :
    Nat.gcd p q = 1 := by
  rcases hp.2 _ (Nat.gcd_dvd_left p q) with h1 | heq
  · exact h1
  · exfalso; exact hne (prime_dvd_prime hp hq (heq ▸ Nat.gcd_dvd_right p q))

theorem prime_coprime_of_not_dvd {p a : Nat} (hp : IsPrime p) (hnd : ¬ p ∣ a) :
    Nat.gcd p a = 1 := by
  rcases hp.2 _ (Nat.gcd_dvd_left p a) with h1 | heq
  · exact h1
  · exfalso; exact hnd (heq ▸ Nat.gcd_dvd_right p a)

theorem odd_prime_ge_three {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) : 3 ≤ p := by
  have := hp.1; omega

theorem sigmaPow_mod_eq_one {p : Nat} (hp : 2 ≤ p) (e : Nat) : sigmaPow p e % p = 1 := by
  induction e with
  | zero => simp [sigmaPow]; exact Nat.mod_eq_of_lt (by omega)
  | succ e ih =>
    rw [sigmaPow_succ, Nat.add_mod, ih]
    have hpow : p ^ (e + 1) % p = 0 :=
      Nat.mod_eq_zero_of_dvd (by rw [Nat.pow_succ]; exact Nat.dvd_mul_left p _)
    rw [hpow, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]

theorem not_dvd_sigmaPow {p : Nat} (hp : IsPrime p) (e : Nat) : ¬ p ∣ sigmaPow p e := by
  intro hd
  have h0 : sigmaPow p e % p = 0 := Nat.mod_eq_zero_of_dvd hd
  have h1 : sigmaPow p e % p = 1 := sigmaPow_mod_eq_one hp.1 e
  omega

theorem coprime_prime_pow_sigmaPow {p : Nat} (hp : IsPrime p) (e : Nat) :
    Nat.gcd (p ^ e) (sigmaPow p e) = 1 :=
  Nat.Coprime.pow_left e (prime_coprime_of_not_dvd hp (not_dvd_sigmaPow hp e))

theorem sigmaPow_even_odd {p : Nat} (hodd : p % 2 = 1) (b : Nat) :
    sigmaPow p (2 * b) % 2 = 1 := by
  induction b with
  | zero => simp [sigmaPow]
  | succ b ih =>
    have hstep : 2 * (b + 1) = (2 * b + 1) + 1 := by omega
    rw [hstep, sigmaPow_succ, sigmaPow_succ]
    have hgen : ∀ k, p ^ k % 2 = 1 := by
      intro k; induction k with
      | zero => simp
      | succ k ihk => rw [Nat.pow_succ, Nat.mul_mod, ihk, hodd]
    have hp1 := hgen (2 * b + 1)
    have hp2 := hgen (2 * b + 1 + 1)
    omega

/-! =========================================================================
    SECTION 2: MULTIPLICATIVITY OF `sigma`
    ========================================================================= -/

theorem listSum_eq_of_nodup_iff {L1 L2 : List Nat}
    (h1 : L1.Nodup) (h2 : L2.Nodup) (hiff : ∀ x, x ∈ L1 ↔ x ∈ L2) :
    listSum L1 = listSum L2 := by
  induction L1 generalizing L2 with
  | nil =>
    cases L2 with
    | nil => rfl
    | cons y rest => exfalso; have h := (hiff y).mpr (by simp); simp at h
  | cons a rest ih =>
    rcases List.nodup_cons.mp h1 with ⟨ha_not, hnd_r⟩
    have ha2 : a ∈ L2 := (hiff a).mp (by simp)
    have hsplit : ∀ (L : List Nat), L.Nodup → a ∈ L →
        listSum L = a + listSum (L.filter fun x => x != a) := by
      intro L hnd ha
      induction L with
      | nil => simp at ha
      | cons b tl ihl =>
        rcases List.nodup_cons.mp hnd with ⟨hb_not, hnd_tl⟩
        cases ha with
        | head =>
          have hf : tl.filter (fun x => x != a) = tl :=
            List.filter_eq_self.mpr fun x hx => by simp; intro h; exact hb_not (h ▸ hx)
          simp [listSum, hf]
        | tail _ ha' =>
          have hne : b ≠ a := fun h => hb_not (h ▸ ha')
          simp only [List.filter_cons, bne_iff_ne, ne_eq, hne, not_false_eq_true, ↓reduceIte, listSum]
          rw [ihl hnd_tl ha']; omega
    rw [hsplit L2 h2 ha2]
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
    simp only [listSum, hih]

theorem listSum_append (A B : List Nat) : listSum (A ++ B) = listSum A + listSum B := by
  induction A with
  | nil => simp [listSum]
  | cons x rest ih => simp [listSum, ih, Nat.add_assoc]

theorem listSum_map_mul (c : Nat) (B : List Nat) :
    listSum (B.map fun y => c * y) = c * listSum B := by
  induction B with
  | nil => simp [listSum]
  | cons y rest ih => simp [listSum, ih, Nat.mul_add]

theorem listSum_flatMap_mul (A B : List Nat) :
    listSum (A.flatMap fun x => B.map fun y => x * y) = listSum A * listSum B := by
  induction A with
  | nil => simp [listSum]
  | cons x rest ih =>
    simp only [List.flatMap_cons, listSum_append, listSum_map_mul, listSum, ih, Nat.add_mul]

theorem mem_divs_iff {n d : Nat} (hn : 0 < n) : d ∈ divs n ↔ 1 ≤ d ∧ d ∣ n := by
  simp only [divs, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨_, hd1, hmod⟩; exact ⟨hd1, Nat.dvd_of_mod_eq_zero hmod⟩
  · rintro ⟨hd1, hdvd⟩
    have hle := Nat.le_of_dvd hn hdvd
    exact ⟨by omega, hd1, Nat.mod_eq_zero_of_dvd hdvd⟩

theorem nodup_divs (n : Nat) : (divs n).Nodup :=
  List.Pairwise.filter _ List.nodup_range

theorem sigma_one : sigma 1 = 1 := by decide

theorem sigma_mul_coprime {a b : Nat} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.gcd a b = 1) :
    sigma (a * b) = sigma a * sigma b := by
  change listSum (divs (a * b)) = listSum (divs a) * listSum (divs b)
  rw [← listSum_flatMap_mul]
  let M := (divs a).flatMap fun x => (divs b).map fun y => x * y
  have hM_nd : M.Nodup := by
    have hndA := nodup_divs a
    have hndB := nodup_divs b
    have hcop_div : ∀ x y, x ∣ a → y ∣ b → Nat.gcd x y = 1 := by
      intro x y hxa hyb
      have h1 : Nat.gcd x y ∣ Nat.gcd a b :=
        Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left _ _) hxa) (Nat.dvd_trans (Nat.gcd_dvd_right _ _) hyb)
      rw [hcop] at h1
      have hpos : 0 < Nat.gcd x y := Nat.gcd_pos_of_pos_left y (by
        rcases Nat.eq_zero_or_pos x with rfl | h; (· rcases hxa with ⟨k, hk⟩; simp at hk; omega); exact h)
      exact Nat.le_antisymm (Nat.le_of_dvd (by decide) h1) hpos
    have hinj : ∀ x1 x2 y1 y2, x1 ∈ divs a → x2 ∈ divs a → y1 ∈ divs b → y2 ∈ divs b →
        x1 * y1 = x2 * y2 → x1 = x2 ∧ y1 = y2 := by
      intro x1 x2 y1 y2 hx1 hx2 hy1 hy2 heq
      have ⟨hx1p, hx1d⟩ := (mem_divs_iff ha).mp hx1
      have ⟨_, hx2d⟩ := (mem_divs_iff ha).mp hx2
      have ⟨_, hy1d⟩ := (mem_divs_iff hb).mp hy1
      have ⟨_, hy2d⟩ := (mem_divs_iff hb).mp hy2
      have h1 : x1 ∣ x2 := Nat.Coprime.dvd_of_dvd_mul_right (hcop_div x1 y2 hx1d hy2d) ⟨y1, by rw [← heq]⟩
      have h2 : x2 ∣ x1 := Nat.Coprime.dvd_of_dvd_mul_right (hcop_div x2 y1 hx2d hy1d) ⟨y2, by rw [heq]⟩
      have hxeq : x1 = x2 := Nat.dvd_antisymm h1 h2
      subst hxeq
      exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega) heq⟩
    have hgen : ∀ A : List Nat, A.Nodup → (∀ x ∈ A, x ∈ divs a) →
        (A.flatMap fun x => (divs b).map fun y => x * y).Nodup := by
      intro A hndA' hsubA
      induction A with
      | nil => simp
      | cons x rest ih =>
        rcases List.nodup_cons.mp hndA' with ⟨hx_not, hnd_r⟩
        simp only [List.flatMap_cons]
        rw [List.nodup_append]
        refine ⟨?_, ih hnd_r (fun z hz => hsubA z (by simp [hz])), ?_⟩
        · have hxp := ((mem_divs_iff ha).mp (hsubA x (by simp))).1
          have hmap_nd : ∀ B : List Nat, B.Nodup → (B.map fun y => x * y).Nodup := by
            intro B hB; induction B with
            | nil => simp
            | cons y tl ihb =>
              rcases List.nodup_cons.mp hB with ⟨hy_not, hnd_tl⟩
              refine List.nodup_cons.mpr ⟨?_, ihb hnd_tl⟩
              intro hmem; rcases List.mem_map.mp hmem with ⟨y', hy', heq⟩
              exact hy_not ((Nat.eq_of_mul_eq_mul_left (by omega) heq) ▸ hy')
          exact hmap_nd (divs b) hndB
        · intro u hu1 v hv2 heq
          subst heq
          rcases List.mem_map.mp hu1 with ⟨y1, hy1, rfl⟩
          rcases List.mem_flatMap.mp hv2 with ⟨x2, hx2, hv2'⟩
          rcases List.mem_map.mp hv2' with ⟨y2, hy2, heq2⟩
          have ⟨hxeq, _⟩ := hinj x x2 y1 y2 (hsubA x (by simp)) (hsubA x2 (by simp [hx2])) hy1 hy2 heq2.symm
          exact hx_not (hxeq ▸ hx2)
    exact hgen (divs a) hndA (fun _ h => h)
  apply listSum_eq_of_nodup_iff (nodup_divs (a * b)) hM_nd
  intro d
  rw [mem_divs_iff (Nat.mul_pos ha hb)]
  simp only [M, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨hd1, hd_dvd⟩
    let d1 := Nat.gcd d a
    let d2 := Nat.gcd d b
    have hd1_pos : 1 ≤ d1 := Nat.gcd_pos_of_pos_left a (by omega)
    have hd2_pos : 1 ≤ d2 := Nat.gcd_pos_of_pos_left b (by omega)
    have hcop_d : Nat.gcd d1 d2 = 1 := by
      have h1 : Nat.gcd d1 d2 ∣ Nat.gcd a b :=
        Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right d a))
          (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right d b))
      rw [hcop] at h1
      exact Nat.le_antisymm (Nat.le_of_dvd (by decide) h1) (Nat.gcd_pos_of_pos_left _ (by omega))
    have hmul_dvd : d1 * d2 ∣ d :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop_d (Nat.gcd_dvd_left d a) (Nat.gcd_dvd_left d b)
    have hd_dvd_mul : d ∣ d1 * d2 := by
      rcases Nat.gcd_dvd_left d a with ⟨k, hk⟩
      rcases Nat.gcd_dvd_right d a with ⟨a', ha'⟩
      have hcop_ka' : Nat.gcd k a' = 1 := by
        have h1 : d1 * Nat.gcd k a' ∣ d1 := by
          have hd_k : d1 * Nat.gcd k a' ∣ d := by rw [hk]; exact Nat.mul_dvd_mul_left d1 (Nat.gcd_dvd_left k a')
          have ha_k : d1 * Nat.gcd k a' ∣ a := by rw [ha']; exact Nat.mul_dvd_mul_left d1 (Nat.gcd_dvd_right k a')
          exact Nat.dvd_gcd hd_k ha_k
        have h2 : Nat.gcd k a' ∣ 1 :=
          (Nat.mul_dvd_mul_iff_left (by omega : 0 < d1)).mp (by simpa using h1)
        have hpos : 0 < Nat.gcd k a' := Nat.gcd_pos_of_pos_left a' (by
          rcases Nat.eq_zero_or_pos k with rfl | h; (· simp at hk; omega); exact h)
        exact Nat.le_antisymm (Nat.le_of_dvd (by decide) h2) hpos
      have hk_dvd_b : k ∣ b := by
        have h1 : d1 * k ∣ d1 * (a' * b) := by rw [← hk, ← Nat.mul_assoc, ← ha']; exact hd_dvd
        exact Nat.Coprime.dvd_of_dvd_mul_left hcop_ka' ((Nat.mul_dvd_mul_iff_left (by omega : 0 < d1)).mp h1)
      rw [hk]; exact Nat.mul_dvd_mul_left d1 (Nat.dvd_gcd ⟨d1, by rw [Nat.mul_comm, ← hk]⟩ hk_dvd_b)
    exact ⟨d1, (mem_divs_iff ha).mpr ⟨hd1_pos, Nat.gcd_dvd_right d a⟩,
      d2, (mem_divs_iff hb).mpr ⟨hd2_pos, Nat.gcd_dvd_right d b⟩, Nat.dvd_antisymm hmul_dvd hd_dvd_mul⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    have ⟨hxp, hxd⟩ := (mem_divs_iff ha).mp hx
    have ⟨hyp, hyd⟩ := (mem_divs_iff hb).mp hy
    exact ⟨Nat.mul_pos (by omega) (by omega), Nat.mul_dvd_mul hxd hyd⟩

theorem dvd_prime_pow_iff {p : Nat} (hp : IsPrime p) (e d : Nat) :
    d ∣ p ^ e ↔ ∃ i, i ≤ e ∧ d = p ^ i := by
  induction e generalizing d with
  | zero =>
    simp only [Nat.pow_zero, Nat.le_zero]
    constructor
    · intro hd; exact ⟨0, rfl, Nat.le_antisymm (Nat.le_of_dvd (by decide : 0 < 1) hd)
        (by rcases Nat.eq_zero_or_pos d with rfl | h; (· rcases hd with ⟨k, hk⟩; simp at hk); exact h)⟩
    · rintro ⟨_, rfl, rfl⟩; exact Nat.dvd_refl 1
  | succ e ih =>
    constructor
    · intro hd
      by_cases hpd : p ∣ d
      · rcases hpd with ⟨q, hq⟩
        have hq_dvd : q ∣ p ^ e := by
          rw [hq, Nat.pow_succ, Nat.mul_comm (p ^ e) p] at hd
          exact (Nat.mul_dvd_mul_iff_left (by have := hp.1; omega)).mp hd
        rcases (ih q).mp hq_dvd with ⟨i, hi, rfl⟩
        exact ⟨i + 1, by omega, by rw [hq, Nat.pow_succ, Nat.mul_comm]⟩
      · have hcop : Nat.gcd d (p ^ (e + 1)) = 1 :=
          Nat.Coprime.pow_right (e + 1) (Nat.Coprime.symm (prime_coprime_of_not_dvd hp hpd))
        have hd1 : d ∣ 1 := by
          have : d ∣ Nat.gcd d (p ^ (e + 1)) := Nat.dvd_gcd (Nat.dvd_refl d) hd
          rw [hcop] at this; exact this
        have hdeq : d = 1 := Nat.le_antisymm (Nat.le_of_dvd (by decide) hd1)
          (by rcases Nat.eq_zero_or_pos d with rfl | h; (· rcases hd1 with ⟨k, hk⟩; simp at hk); exact h)
        exact ⟨0, by omega, hdeq⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨p ^ (e + 1 - i), by rw [← Nat.pow_add, Nat.add_sub_cancel' hi]⟩

theorem sigma_prime_pow {p : Nat} (hp : IsPrime p) (e : Nat) :
    sigma (p ^ e) = sigmaPow p e := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have hpe_pos : 0 < p ^ e := Nat.pow_pos hp_pos
  change listSum (divs (p ^ e)) = sigmaPow p e
  have hsum_range : ∀ k, listSum ((List.range (k + 1)).map fun i => p ^ i) = sigmaPow p k := by
    intro k; induction k with
    | zero => simp [sigmaPow, listSum]
    | succ k ih =>
      rw [List.range_succ, List.map_append, listSum_append, ih]
      simp [sigmaPow, listSum]
  rw [← hsum_range e]
  have hnd_pow : ((List.range (e + 1)).map fun i => p ^ i).Nodup := by
    have hinj : ∀ i j, p ^ i = p ^ j → i = j := by
      intro i j heq
      by_cases hlt : i < j
      · exfalso; have := Nat.pow_lt_pow_right hp.1 hlt; omega
      · by_cases hgt : j < i
        · exfalso; have := Nat.pow_lt_pow_right hp.1 hgt; omega
        · omega
    have hgen : ∀ L : List Nat, L.Nodup → (L.map fun i => p ^ i).Nodup := by
      intro L hnd; induction L with
      | nil => simp
      | cons a rest ih =>
        rcases List.nodup_cons.mp hnd with ⟨ha, hr⟩
        refine List.nodup_cons.mpr ⟨?_, ih hr⟩
        intro hmem; rcases List.mem_map.mp hmem with ⟨b, hb, heq⟩
        exact ha ((hinj b a heq) ▸ hb)
    exact hgen (List.range (e + 1)) List.nodup_range
  apply listSum_eq_of_nodup_iff (nodup_divs (p ^ e)) hnd_pow
  intro d
  rw [mem_divs_iff hpe_pos, dvd_prime_pow_iff hp e d]
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, i, hi, rfl⟩; exact ⟨i, by omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨Nat.pow_pos hp_pos, i, by omega, rfl⟩

theorem sigma_ge_self {n : Nat} (hn : 0 < n) : n ≤ sigma n := by
  change n ≤ listSum (divs n)
  have hmem : n ∈ divs n := (mem_divs_iff hn).mpr ⟨hn, Nat.dvd_refl n⟩
  have hle : ∀ (L : List Nat), n ∈ L → n ≤ listSum L := by
    intro L h; induction L with
    | nil => simp at h
    | cons a tl ih =>
      simp only [listSum]
      cases h with
      | head => omega
      | tail _ ht => have := ih ht; omega
  exact hle (divs n) hmem

theorem sigma_pos {n : Nat} (hn : 0 < n) : 0 < sigma n :=
  Nat.lt_of_lt_of_le hn (sigma_ge_self hn)

theorem sigma_gt_self {n : Nat} (hn : 1 < n) : n < sigma n := by
  change n < listSum (divs n)
  have h1 : 1 ∈ divs n := (mem_divs_iff (by omega)).mpr ⟨by decide, Nat.one_dvd n⟩
  have hn_mem : n ∈ divs n := (mem_divs_iff (by omega)).mpr ⟨by omega, Nat.dvd_refl n⟩
  have hnd := nodup_divs n
  have hgen : ∀ (L : List Nat), L.Nodup → 1 ∈ L → n ∈ L → 1 + n ≤ listSum L := by
    intro L hL h1L hnL
    induction L with
    | nil => simp at h1L
    | cons a tl ih =>
      rcases List.nodup_cons.mp hL with ⟨ha_not, hnd_tl⟩
      have hge_mem : ∀ (l : List Nat) (x : Nat), x ∈ l → x ≤ listSum l := by
        intro l x hx; induction l with
        | nil => simp at hx
        | cons b rest ihr =>
          simp only [listSum]
          cases hx with
          | head => omega
          | tail _ ht => have := ihr ht; omega
      simp only [listSum]
      cases h1L with
      | head =>
        cases hnL with
        | head => omega
        | tail _ hnt => have := hge_mem tl n hnt; omega
      | tail _ h1t =>
        cases hnL with
        | head => have := hge_mem tl 1 h1t; omega
        | tail _ hnt => have := ih hnd_tl h1t hnt; omega
  have := hgen (divs n) hnd h1 hn_mem
  omega

theorem sigma_prime_pow_ratio_lt {p a R : Nat} (hp : IsPrime p) (hR : 2 ≤ R) (hpR : R ≤ p) :
    sigma (p ^ a) * (R - 1) < p ^ a * R := by
  rw [sigma_prime_pow hp a]
  have h1 := sigmaPow_lt_ratio (e := a) (by have := hp.1; omega)
  have h2 : p * (R - 1) ≤ (p - 1) * R := by
    have : p * (R - 1) + p = p * R := by
      calc p * (R - 1) + p = p * (R - 1) + p * 1 := by rw [Nat.mul_one]
        _ = p * (R - 1 + 1) := by rw [← Nat.mul_add]
        _ = p * R := by rw [Nat.sub_add_cancel (by omega)]
    have : (p - 1) * R + R = p * R := by
      calc (p - 1) * R + R = (p - 1) * R + 1 * R := by rw [Nat.one_mul]
        _ = (p - 1 + 1) * R := by rw [← Nat.add_mul]
        _ = p * R := by rw [Nat.sub_add_cancel (by omega)]
    omega
  have h3 : (p - 1) * (sigmaPow p a * (R - 1)) < (p - 1) * (p ^ a * R) := by
    calc (p - 1) * (sigmaPow p a * (R - 1))
        = (sigmaPow p a * (p - 1)) * (R - 1) := by ac_rfl
      _ < (p ^ a * p) * (R - 1) := Nat.mul_lt_mul_of_pos_right h1 (by omega)
      _ = p ^ a * (p * (R - 1)) := by ac_rfl
      _ ≤ p ^ a * ((p - 1) * R) := Nat.mul_le_mul_left _ h2
      _ = (p - 1) * (p ^ a * R) := by ac_rfl
  exact Nat.lt_of_mul_lt_mul_left h3

/-! =========================================================================
    SECTION 3: SORTED PRIME FACTORS, `omega`, `vp`, AND `blockProd`
    ========================================================================= -/

def isPrimeBool (n : Nat) : Bool :=
  decide (2 ≤ n) && !(List.range n).any (fun d => decide (2 ≤ d) && (n % d == 0))

theorem isPrimeBool_iff {n : Nat} : isPrimeBool n = true ↔ IsPrime n := by
  unfold isPrimeBool IsPrime
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · rintro ⟨hn2, hno⟩
    refine ⟨hn2, fun d hd => ?_⟩
    have hd_pos : 0 < d := by
      rcases Nat.eq_zero_or_pos d with rfl | h0; (· rcases hd with ⟨k, hk⟩; simp at hk; omega); exact h0
    have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hd
    by_cases h1 : d = 1
    · exact Or.inl h1
    · by_cases h2 : d = n
      · exact Or.inr h2
      · exfalso
        have hany : (List.range n).any (fun d => decide (2 ≤ d) && (n % d == 0)) = true := by
          rw [List.any_eq_true]
          exact ⟨d, List.mem_range.mpr (by omega), by
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
            exact ⟨by omega, Nat.mod_eq_zero_of_dvd hd⟩⟩
        rw [hany] at hno; exact Bool.noConfusion hno
  · rintro ⟨hn2, hdiv⟩
    refine ⟨hn2, ?_⟩
    cases h : (List.range n).any (fun d => decide (2 ≤ d) && (n % d == 0)) with
    | false => rfl
    | true =>
      exfalso
      rcases List.any_eq_true.mp h with ⟨d, hd_mem, hd_cond⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd_cond
      have hlt : d < n := List.mem_range.mp hd_mem
      rcases hdiv d (Nat.dvd_of_mod_eq_zero hd_cond.2) with rfl | rfl <;> omega

/-- Sorted list of all distinct prime divisors of `n` in strictly increasing order. -/
def primeFactors (n : Nat) : List Nat :=
  (List.range (n + 1)).filter (fun p => isPrimeBool p && (n % p == 0))

/-- Number of distinct prime divisors `ω(n)`. -/
def omega (n : Nat) : Nat := (primeFactors n).length

theorem mem_primeFactors_iff {n p : Nat} (hn : 0 < n) :
    p ∈ primeFactors n ↔ IsPrime p ∧ p ∣ n := by
  unfold primeFactors
  rw [List.mem_filter, List.mem_range]
  simp only [Bool.and_eq_true, beq_iff_eq, isPrimeBool_iff]
  constructor
  · rintro ⟨_, hp, hmod⟩; exact ⟨hp, Nat.dvd_of_mod_eq_zero hmod⟩
  · rintro ⟨hp, hdvd⟩
    exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hn hdvd), hp, Nat.mod_eq_zero_of_dvd hdvd⟩

def StrictlyInc : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a < b ∧ StrictlyInc (b :: rest)

theorem strictlyInc_head_lt_mem {a : Nat} {tl : List Nat}
    (h : StrictlyInc (a :: tl)) : ∀ x ∈ tl, a < x := by
  induction tl generalizing a with
  | nil => intro x hx; simp at hx
  | cons b rest ih =>
    intro x hx
    rcases h with ⟨hab, hrest⟩
    cases hx with
    | head => exact hab
    | tail _ hxm => exact Nat.lt_trans hab (ih hrest x hxm)

theorem strictlyInc_cons {a : Nat} {tl : List Nat}
    (hlt : ∀ x ∈ tl, a < x) (htl : StrictlyInc tl) : StrictlyInc (a :: tl) := by
  cases tl with
  | nil => trivial
  | cons b rest => exact ⟨hlt b (List.Mem.head rest), htl⟩

theorem strictlyInc_tail {a : Nat} {tl : List Nat} (h : StrictlyInc (a :: tl)) : StrictlyInc tl := by
  cases tl with
  | nil => trivial
  | cons _ _ => exact h.2

theorem strictlyInc_filter {L : List Nat} {f : Nat → Bool} (h : StrictlyInc L) :
    StrictlyInc (L.filter f) := by
  induction L with
  | nil => trivial
  | cons a tl ih =>
    simp only [List.filter]
    cases f a with
    | false => exact ih (strictlyInc_tail h)
    | true =>
      apply strictlyInc_cons _ (ih (strictlyInc_tail h))
      intro x hx
      exact strictlyInc_head_lt_mem h x (List.mem_filter.mp hx).1

theorem strictlyInc_range_aux (start len : Nat) :
    StrictlyInc (List.range' start len) := by
  induction len generalizing start with
  | zero => trivial
  | succ k ih =>
    simp only [List.range']
    apply strictlyInc_cons _ (ih (start + 1))
    intro x hx
    rw [List.mem_range'] at hx
    rcases hx with ⟨i, _, rfl⟩; omega

theorem strictlyInc_range (n : Nat) : StrictlyInc (List.range n) := by
  rw [List.range_eq_range']; exact strictlyInc_range_aux 0 n

theorem strictlyInc_primeFactors (n : Nat) : StrictlyInc (primeFactors n) :=
  strictlyInc_filter (strictlyInc_range (n + 1))

theorem strictlyInc_nodup {L : List Nat} (h : StrictlyInc L) : L.Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a tl ih =>
    rw [List.nodup_cons]
    refine ⟨fun hmem => ?_, ih (strictlyInc_tail h)⟩
    have := strictlyInc_head_lt_mem h a hmem; omega

def vpAux : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, p, n => if n % p == 0 then 1 + vpAux fuel p (n / p) else 0

def vp (p n : Nat) : Nat := if 2 ≤ p ∧ 0 < n then vpAux n p n else 0

theorem vpAux_spec : ∀ fuel p n, 2 ≤ p → 0 < n → n ≤ fuel →
    p ^ vpAux fuel p n ∣ n ∧ ¬ p ^ (vpAux fuel p n + 1) ∣ n := by
  intro fuel
  induction fuel with
  | zero => intro p n _ hn hle; omega
  | succ f ih =>
    intro p n hp hn hle
    unfold vpAux
    by_cases hmod : n % p = 0
    · simp only [beq_iff_eq, hmod, ↓reduceIte]
      have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hmod
      have hdiv_pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hdvd) (by omega)
      have hdiv_lt : n / p < n := Nat.div_lt_self hn (by omega)
      have hmul_eq : p * (n / p) = n := Nat.mul_div_cancel' hdvd
      rcases ih p (n / p) hp hdiv_pos (by omega) with ⟨h1, h2⟩
      constructor
      · rcases h1 with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        rw [Nat.add_comm 1, Nat.pow_succ]
        calc n = p * (n / p) := hmul_eq.symm
          _ = p * (p ^ vpAux f p (n / p) * k) := congrArg (p * ·) hk
          _ = p ^ vpAux f p (n / p) * p * k := by ac_rfl
      · intro ⟨k, hk⟩
        apply h2
        refine ⟨k, ?_⟩
        have heq : p * (n / p) = p * (p ^ (vpAux f p (n / p) + 1) * k) := by
          calc p * (n / p) = n := hmul_eq
            _ = p ^ (1 + vpAux f p (n / p) + 1) * k := hk
            _ = p ^ (vpAux f p (n / p) + 1 + 1) * k := by rw [Nat.add_comm 1]
            _ = p ^ (vpAux f p (n / p) + 1) * p * k := by rw [Nat.pow_succ]
            _ = p * (p ^ (vpAux f p (n / p) + 1) * k) := by ac_rfl
        exact Nat.mul_left_cancel (by omega : 0 < p) heq
    · simp only [beq_iff_eq, hmod, ↓reduceIte, Nat.pow_zero, Nat.one_dvd, Nat.zero_add, Nat.pow_one]
      exact ⟨trivial, fun hd => hmod (Nat.mod_eq_zero_of_dvd hd)⟩

theorem vp_pow_dvd {p n : Nat} (hp : IsPrime p) (hn : 0 < n) : p ^ vp p n ∣ n := by
  unfold vp; simp only [hp.1, hn, and_self, ↓reduceIte]
  exact (vpAux_spec n p n hp.1 hn (Nat.le_refl n)).1

theorem vp_not_pow_succ_dvd {p n : Nat} (hp : IsPrime p) (hn : 0 < n) : ¬ p ^ (vp p n + 1) ∣ n := by
  unfold vp; simp only [hp.1, hn, and_self, ↓reduceIte]
  exact (vpAux_spec n p n hp.1 hn (Nat.le_refl n)).2

theorem vp_pos_of_dvd {p n : Nat} (hp : IsPrime p) (hn : 0 < n) (hd : p ∣ n) : 1 ≤ vp p n := by
  rcases Nat.eq_zero_or_pos (vp p n) with h0 | hpos
  · exfalso; have hno := vp_not_pow_succ_dvd hp hn
    rw [h0, Nat.zero_add, Nat.pow_one] at hno; exact hno hd
  · exact hpos

theorem vp_unique {p n e : Nat} (hp : IsPrime p) (hn : 0 < n)
    (h1 : p ^ e ∣ n) (h2 : ¬ p ^ (e + 1) ∣ n) : vp p n = e := by
  have hv1 := vp_pow_dvd hp hn
  have hv2 := vp_not_pow_succ_dvd hp hn
  by_cases hlt : vp p n < e
  · exfalso; apply hv2
    exact Nat.dvd_trans ⟨p ^ (e - (vp p n + 1)), by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]⟩ h1
  · by_cases hgt : e < vp p n
    · exfalso; apply h2
      exact Nat.dvd_trans ⟨p ^ (vp p n - (e + 1)), by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]⟩ hv1
    · omega

def blockProd (n : Nat) : List Nat → Nat
  | [] => 1
  | p :: rest => p ^ vp p n * blockProd n rest

theorem blockProd_append (n : Nat) (L₁ L₂ : List Nat) :
    blockProd n (L₁ ++ L₂) = blockProd n L₁ * blockProd n L₂ := by
  induction L₁ with
  | nil => simp [blockProd]
  | cons p rest ih => simp only [List.cons_append, blockProd, ih, Nat.mul_assoc]

theorem blockProd_pos {n : Nat} {L : List Nat} (hL : ∀ p ∈ L, IsPrime p) :
    0 < blockProd n L := by
  induction L with
  | nil => simp [blockProd]
  | cons p rest ih =>
    simp only [blockProd]
    have hp := hL p (List.Mem.head rest)
    exact Nat.mul_pos (Nat.pow_pos (by have := hp.1; omega))
      (ih (fun q hq => hL q (List.Mem.tail p hq)))

theorem coprime_prime_blockProd {n q : Nat} {L : List Nat}
    (hq : IsPrime q) (hL : ∀ p ∈ L, IsPrime p) (hnot : q ∉ L) :
    Nat.gcd q (blockProd n L) = 1 := by
  induction L with
  | nil => simp [blockProd]
  | cons p rest ih =>
    simp only [blockProd]
    have hp := hL p (List.Mem.head rest)
    have hne : q ≠ p := fun heq => hnot (heq ▸ List.Mem.head rest)
    have hnot' : q ∉ rest := fun h => hnot (List.Mem.tail p h)
    exact Nat.Coprime.mul_right
      (Nat.Coprime.pow_right (vp p n) (prime_coprime_of_ne hq hp hne))
      (ih (fun r hr => hL r (List.Mem.tail p hr)) hnot')

theorem coprime_blockProd_disjoint {n : Nat} {L₁ L₂ : List Nat}
    (h1 : ∀ p ∈ L₁, IsPrime p) (h2 : ∀ p ∈ L₂, IsPrime p)
    (hdisj : ∀ p ∈ L₁, p ∉ L₂) :
    Nat.gcd (blockProd n L₁) (blockProd n L₂) = 1 := by
  induction L₁ with
  | nil => simp [blockProd]
  | cons p rest ih =>
    simp only [blockProd]
    have hp := h1 p (List.Mem.head rest)
    exact Nat.Coprime.mul_left
      (Nat.Coprime.pow_left (vp p n) (coprime_prime_blockProd hp h2 (hdisj p (List.Mem.head rest))))
      (ih (fun r hr => h1 r (List.Mem.tail p hr)) (fun r hr => hdisj r (List.Mem.tail p hr)))

theorem blockProd_dvd {n : Nat} {L : List Nat} (hn : 0 < n)
    (hnd : L.Nodup) (hL : ∀ p ∈ L, IsPrime p ∧ p ∣ n) :
    blockProd n L ∣ n := by
  induction L with
  | nil => simp [blockProd]
  | cons p rest ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnot, hnd_rest⟩
    have hp := (hL p (List.Mem.head rest)).1
    have hrest : ∀ r ∈ rest, IsPrime r ∧ r ∣ n := fun r hr => hL r (List.Mem.tail p hr)
    simp only [blockProd]
    have hcop : Nat.gcd (p ^ vp p n) (blockProd n rest) = 1 :=
      Nat.Coprime.pow_left (vp p n) (coprime_prime_blockProd hp (fun r hr => (hrest r hr).1) hnot)
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop (vp_pow_dvd hp hn) (ih hnd_rest hrest)

theorem eq_blockProd_primeFactors {n : Nat} (hn : 0 < n) :
    n = blockProd n (primeFactors n) := by
  have hL : ∀ p ∈ primeFactors n, IsPrime p ∧ p ∣ n := fun p hp => (mem_primeFactors_iff hn).mp hp
  have hdvd := blockProd_dvd hn (strictlyInc_nodup (strictlyInc_primeFactors n)) hL
  rcases hdvd with ⟨k, hk⟩
  have hk_pos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | h0; (· simp at hk; omega); exact h0
  by_cases hk1 : k = 1
  · subst hk1; simpa using hk
  · exfalso
    rcases exists_prime_dvd (by omega : 2 ≤ k) with ⟨p, hp, hpk⟩
    have hpn : p ∣ n := by rw [hk]; exact Nat.dvd_trans hpk (Nat.dvd_mul_left _ _)
    have hp_mem : p ∈ primeFactors n := (mem_primeFactors_iff hn).mpr ⟨hp, hpn⟩
    have hbp_dvd : p ^ vp p n ∣ blockProd n (primeFactors n) := by
      have hgen : ∀ L, p ∈ L → p ^ vp p n ∣ blockProd n L := by
        intro L hmem; induction L with
        | nil => simp at hmem
        | cons a tl ih =>
          simp only [blockProd]
          cases hmem with
          | head => exact Nat.dvd_mul_right _ _
          | tail _ ht => exact Nat.dvd_trans (ih ht) (Nat.dvd_mul_left _ _)
      exact hgen (primeFactors n) hp_mem
    have hsucc_dvd : p ^ (vp p n + 1) ∣ n := by
      have h1 : p ^ (vp p n + 1) ∣ blockProd n (primeFactors n) * k := by
        rw [Nat.pow_succ]; exact Nat.mul_dvd_mul hbp_dvd hpk
      rwa [← hk] at h1
    exact vp_not_pow_succ_dvd hp hn hsucc_dvd

theorem sigma_blockProd {n : Nat} {L : List Nat}
    (hnd : L.Nodup) (hL : ∀ p ∈ L, IsPrime p) :
    sigma (blockProd n L) = L.foldr (fun p acc => sigmaPow p (vp p n) * acc) 1 := by
  induction L with
  | nil => simp [blockProd, sigma_one]
  | cons p rest ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnot, hnd_rest⟩
    have hp := hL p (List.Mem.head rest)
    have hrest : ∀ r ∈ rest, IsPrime r := fun r hr => hL r (List.Mem.tail p hr)
    simp only [blockProd, List.foldr]
    have hcop : Nat.gcd (p ^ vp p n) (blockProd n rest) = 1 :=
      Nat.Coprime.pow_left (vp p n) (coprime_prime_blockProd hp hrest hnot)
    rw [sigma_mul_coprime (Nat.pow_pos (by have := hp.1; omega)) (blockProd_pos hrest) hcop,
        sigma_prime_pow hp (vp p n), ih hnd_rest hrest]

theorem blockProd_eq_of_nodup_iff {n : Nat} {L₁ L₂ : List Nat}
    (h1 : L₁.Nodup) (h2 : L₂.Nodup) (hiff : ∀ x, x ∈ L₁ ↔ x ∈ L₂) :
    blockProd n L₁ = blockProd n L₂ := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons y rest => exfalso; have h := (hiff y).mpr (by simp); simp at h
  | cons a rest ih =>
    rcases List.nodup_cons.mp h1 with ⟨ha_not, hnd_r⟩
    have ha2 : a ∈ L₂ := (hiff a).mp (by simp)
    have hsplit : ∀ (L : List Nat), L.Nodup → a ∈ L →
        blockProd n L = a ^ vp a n * blockProd n (L.filter fun x => x != a) := by
      intro L hnd ha
      induction L with
      | nil => simp at ha
      | cons b tl ihl =>
        rcases List.nodup_cons.mp hnd with ⟨hb_not, hnd_tl⟩
        cases ha with
        | head =>
          have hf : tl.filter (fun x => x != a) = tl :=
            List.filter_eq_self.mpr fun x hx => by simp; intro h; exact hb_not (h ▸ hx)
          simp [blockProd, hf]
        | tail _ ha' =>
          have hne : b ≠ a := fun h => hb_not (h ▸ ha')
          simp only [List.filter_cons, bne_iff_ne, ne_eq, hne, not_false_eq_true, ↓reduceIte, blockProd]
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
    simp only [blockProd, hih]

/-! =========================================================================
    SECTION 4: EULER'S THEOREM & `omega N ≥ 3`
    ========================================================================= -/

theorem sigmaPow_mod4_of_mod4_eq1 {p : Nat} (hp : p % 4 = 1) (a : Nat) :
    sigmaPow p a % 4 = (a + 1) % 4 := by
  induction a with
  | zero => simp [sigmaPow]
  | succ k ih =>
    have hpow : p ^ (k + 1) % 4 = 1 := by
      have hgen : ∀ m, p ^ m % 4 = 1 := by
        intro m; induction m with
        | zero => simp
        | succ m' ihm => rw [Nat.pow_succ, Nat.mul_mod, ihm, hp]
      exact hgen (k + 1)
    rw [sigmaPow, Nat.add_mod, ih, hpow]; omega

theorem sigmaPow_mod4_of_mod4_eq3 {p a : Nat} (hp : p % 4 = 3) (ha : a % 2 = 1) :
    sigmaPow p a % 4 = 0 := by
  have hgen : ∀ k, sigmaPow p (2 * k + 1) % 4 = 0 := by
    intro k; induction k with
    | zero =>
      have : sigmaPow p 1 = 1 + p := by simp [sigmaPow]
      rw [this]; omega
    | succ k ih =>
      have heq : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [heq, sigmaPow, sigmaPow]
      have hsq : ∀ m, p ^ (2 * m) % 4 = 1 := by
        intro m; induction m with
        | zero => simp
        | succ m' ihm =>
          have h2 : 2 * (m' + 1) = 2 * m' + 1 + 1 := by omega
          rw [h2, Nat.pow_succ, Nat.pow_succ, Nat.mul_mod (p ^ (2 * m') * p), Nat.mul_mod (p ^ (2 * m')), ihm, hp]
      have hp2 : p ^ (2 * k + 1 + 1) % 4 = 1 := by
        have : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
        rw [this]; exact hsq (k + 1)
      have hp3 : p ^ (2 * k + 1 + 1 + 1) % 4 = 3 := by
        rw [Nat.pow_succ, Nat.mul_mod, hp2, hp]
      rw [Nat.add_mod (sigmaPow p (2 * k + 1) + _), Nat.add_mod (sigmaPow p (2 * k + 1)), ih, hp2, hp3]
  have : a = 2 * (a / 2) + 1 := by omega
  rw [this]; exact hgen (a / 2)

theorem sigmaPow_odd_mod4 {p a : Nat} (hp : p % 2 = 1) (ha : a % 2 = 1) :
    (p % 4 = 1 ∧ a % 4 = 1 ∧ sigmaPow p a % 4 = 2) ∨ sigmaPow p a % 4 = 0 := by
  by_cases h1 : p % 4 = 1
  · have hm := sigmaPow_mod4_of_mod4_eq1 h1 a
    by_cases ha1 : a % 4 = 1
    · left; exact ⟨h1, ha1, by omega⟩
    · right; omega
  · have h3 : p % 4 = 3 := by omega
    right; exact sigmaPow_mod4_of_mod4_eq3 h3 ha

theorem euler_foldr_classification {N : Nat} {L : List Nat}
    (hodd : ∀ p ∈ L, p % 2 = 1)
    (hmod2 : (L.foldr (fun p acc => sigmaPow p (vp p N) * acc) 1) % 4 = 2) :
    ∃ q ∈ L, q % 4 = 1 ∧ vp q N % 4 = 1 ∧ ∀ p ∈ L, p ≠ q → vp p N % 2 = 0 := by
  induction L with
  | nil => simp at hmod2
  | cons a tl ih =>
    simp only [List.foldr] at hmod2
    have ha_odd : a % 2 = 1 := hodd a (List.Mem.head tl)
    have htl_odd : ∀ p ∈ tl, p % 2 = 1 := fun p hp => hodd p (List.Mem.tail a hp)
    let S := tl.foldr (fun p acc => sigmaPow p (vp p N) * acc) 1
    change (sigmaPow a (vp a N) * S) % 4 = 2 at hmod2
    by_cases ha_ev : vp a N % 2 = 0
    · have hsig_odd : sigmaPow a (vp a N) % 2 = 1 := by
        have h := sigmaPow_even_odd ha_odd (vp a N / 2)
        have heq : 2 * (vp a N / 2) = vp a N := by omega
        rw [heq] at h; exact h
      have hS_mod2 : S % 4 = 2 := by
        rw [Nat.mul_mod] at hmod2
        have : sigmaPow a (vp a N) % 4 = 1 ∨ sigmaPow a (vp a N) % 4 = 3 := by omega
        rcases this with h1 | h3
        · rw [h1] at hmod2; omega
        · rw [h3] at hmod2; omega
      rcases ih htl_odd hS_mod2 with ⟨q, hq_mem, hq4, hvq4, hrest⟩
      refine ⟨q, List.Mem.tail a hq_mem, hq4, hvq4, fun p hp hne => ?_⟩
      cases hp with
      | head => exact ha_ev
      | tail _ hpt => exact hrest p hpt hne
    · have ha_o : vp a N % 2 = 1 := by omega
      rcases sigmaPow_odd_mod4 ha_odd ha_o with ⟨ha4, hva4, hsig2⟩ | hsig0
      · have hS_odd : S % 2 = 1 := by rw [Nat.mul_mod, hsig2] at hmod2; omega
        have hall_ev : ∀ p ∈ tl, vp p N % 2 = 0 := by
          have hgen : ∀ l : List Nat, (∀ p ∈ l, p % 2 = 1) →
              (l.foldr (fun p acc => sigmaPow p (vp p N) * acc) 1) % 2 = 1 →
              ∀ p ∈ l, vp p N % 2 = 0 := by
            intro l; induction l with
            | nil => intro _ _ p hp; simp at hp
            | cons x xs ihx =>
              intro ho hm p hp
              simp only [List.foldr] at hm
              rw [Nat.mul_mod] at hm
              have hx_odd : sigmaPow x (vp x N) % 2 = 1 := by
                by_cases h0 : sigmaPow x (vp x N) % 2 = 0
                · rw [h0, Nat.zero_mul] at hm; omega
                · omega
              have hxs_odd : (xs.foldr (fun p acc => sigmaPow p (vp p N) * acc) 1) % 2 = 1 := by
                by_cases h0 : (xs.foldr (fun p acc => sigmaPow p (vp p N) * acc) 1) % 2 = 0
                · rw [h0, Nat.mul_zero] at hm; omega
                · omega
              cases hp with
              | head =>
                by_cases he : vp x N % 2 = 0
                · exact he
                · exfalso
                  rcases sigmaPow_odd_mod4 (a := vp x N) (ho x (List.Mem.head xs)) (by omega) with ⟨_, _, h2⟩ | h0
                  · omega
                  · omega
              | tail _ hpxs => exact ihx (fun r hr => ho r (List.Mem.tail x hr)) hxs_odd p hpxs
          exact hgen tl htl_odd hS_odd
        refine ⟨a, List.Mem.head tl, ha4, hva4, fun p hp hne => ?_⟩
        cases hp with
        | head => exact absurd rfl hne
        | tail _ hpt => exact hall_ev p hpt
      · exfalso; rw [Nat.mul_mod, hsig0, Nat.zero_mul] at hmod2; omega

theorem euler_odd_perfect {N : Nat} (hperf : IsOddPerfect N) :
    ∃ q ∈ primeFactors N, q % 4 = 1 ∧ vp q N % 4 = 1 ∧
      ∀ p ∈ primeFactors N, p ≠ q → 2 ≤ vp p N ∧ vp p N % 2 = 0 := by
  have hL : ∀ p ∈ primeFactors N, IsPrime p ∧ p ∣ N := fun p hp => (mem_primeFactors_iff hperf.1).mp hp
  have hodd : ∀ p ∈ primeFactors N, p % 2 = 1 := by
    intro p hp
    rcases (hL p hp).2 with ⟨k, hk⟩
    by_cases h : p % 2 = 1; (· exact h)
    exfalso; have h0 : p % 2 = 0 := by omega
    have : N % 2 = 0 := by rw [hk, Nat.mul_mod, h0, Nat.zero_mul]
    have := hperf.2.1; omega
  have hsig : sigma N = (primeFactors N).foldr (fun p acc => sigmaPow p (vp p N) * acc) 1 := by
    calc sigma N = sigma (blockProd N (primeFactors N)) := congrArg sigma (eq_blockProd_primeFactors hperf.1)
      _ = (primeFactors N).foldr (fun p acc => sigmaPow p (vp p N) * acc) 1 :=
          sigma_blockProd (strictlyInc_nodup (strictlyInc_primeFactors N)) (fun p hp => (hL p hp).1)
  have hmod2 : ((primeFactors N).foldr (fun p acc => sigmaPow p (vp p N) * acc) 1) % 4 = 2 := by
    rw [← hsig, hperf.2.2]
    have := hperf.2.1; omega
  rcases euler_foldr_classification hodd hmod2 with ⟨q, hq_mem, hq4, hvq4, hrest⟩
  refine ⟨q, hq_mem, hq4, hvq4, fun p hp hne => ?_⟩
  have hv_pos := vp_pos_of_dvd (hL p hp).1 hperf.1 (hL p hp).2
  have hv_ev := hrest p hp hne
  exact ⟨by omega, hv_ev⟩

theorem odd_prime_of_mem_primeFactors {N p : Nat} (hperf : IsOddPerfect N)
    (hp : p ∈ primeFactors N) : IsPrime p ∧ p % 2 = 1 ∧ 3 ≤ p := by
  have h := (mem_primeFactors_iff hperf.1).mp hp
  have hodd : p % 2 = 1 := by
    rcases h.2 with ⟨k, hk⟩
    by_cases ho : p % 2 = 1; (· exact ho)
    exfalso; have h0 : p % 2 = 0 := by omega
    have : N % 2 = 0 := by rw [hk, Nat.mul_mod, h0, Nat.zero_mul]
    have := hperf.2.1; omega
  exact ⟨h.1, hodd, odd_prime_ge_three h.1 hodd⟩

theorem omega_ge_three {N : Nat} (hperf : IsOddPerfect N) : 3 ≤ omega N := by
  unfold omega
  have hfac := eq_blockProd_primeFactors hperf.1
  have hinc := strictlyInc_primeFactors N
  have hmem : ∀ p ∈ primeFactors N, IsPrime p ∧ p % 2 = 1 ∧ 3 ≤ p :=
    fun p hp => odd_prime_of_mem_primeFactors hperf hp
  cases hpf : primeFactors N with
  | nil =>
    rw [hpf] at hfac; simp only [blockProd] at hfac
    have := hperf.2.2; rw [hfac, sigma_one] at this; omega
  | cons p₁ tl =>
    cases tl with
    | nil =>
      rw [hpf] at hfac; simp only [blockProd, Nat.mul_one] at hfac
      have hp1 := hmem p₁ (by rw [hpf]; exact List.Mem.head [])
      have hrat := sigma_prime_pow_ratio_lt (a := vp p₁ N) hp1.1 (by decide : 2 ≤ 3) hp1.2.2
      rw [← hfac, hperf.2.2] at hrat
      have := hperf.1; omega
    | cons p₂ tl2 =>
      cases tl2 with
      | nil =>
        rw [hpf] at hfac hinc; simp only [blockProd, Nat.mul_one] at hfac
        have hp1 := hmem p₁ (by rw [hpf]; exact List.Mem.head _)
        have hp2 := hmem p₂ (by rw [hpf]; exact List.Mem.tail _ (List.Mem.head _))
        have hlt : p₁ < p₂ := hinc.1
        have hp2_ge5 : 5 ≤ p₂ := by omega
        have hcop : Nat.gcd (p₁ ^ vp p₁ N) (p₂ ^ vp p₂ N) = 1 :=
          Nat.Coprime.pow_left _ (Nat.Coprime.pow_right _ (prime_coprime_of_ne hp1.1 hp2.1 (by omega)))
        have hsig : sigma N = sigma (p₁ ^ vp p₁ N) * sigma (p₂ ^ vp p₂ N) := by
          calc sigma N = sigma (p₁ ^ vp p₁ N * p₂ ^ vp p₂ N) := congrArg sigma hfac
            _ = sigma (p₁ ^ vp p₁ N) * sigma (p₂ ^ vp p₂ N) :=
                sigma_mul_coprime (Nat.pow_pos (by have := hp1.2.2; omega))
                  (Nat.pow_pos (by have := hp2.2.2; omega)) hcop
        have hr1 := sigma_prime_pow_ratio_lt (a := vp p₁ N) hp1.1 (by decide : 2 ≤ 3) hp1.2.2
        have hr2 := sigma_prime_pow_ratio_lt (a := vp p₂ N) hp2.1 (by decide : 2 ≤ 5) hp2_ge5
        have hmul : (sigma (p₁ ^ vp p₁ N) * 2) * (sigma (p₂ ^ vp p₂ N) * 4) <
            (p₁ ^ vp p₁ N * 3) * (p₂ ^ vp p₂ N * 5) := Nat.mul_lt_mul_of_lt_of_lt hr1 hr2
        have h16 : 8 * sigma N < 15 * N := by
          calc 8 * sigma N = (sigma (p₁ ^ vp p₁ N) * 2) * (sigma (p₂ ^ vp p₂ N) * 4) := by rw [hsig]; grind
            _ < (p₁ ^ vp p₁ N * 3) * (p₂ ^ vp p₂ N * 5) := hmul
            _ = 15 * N := by rw [hfac]; grind
        have := hperf.2.2; have := hperf.1; omega
      | cons p₃ tl3 =>
        simp only [List.length_cons]; omega

end DicksonNielsen
