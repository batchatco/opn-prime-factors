/-
  SecondLargestPrime.lean
  =======================
  Zero-dependency Lean 4.36.0 formalization of:
  "Unconditional Power-Saving Upper Bounds on the Second, Third, and j-th Largest
   Prime Factors of an Odd Perfect Number":

    1. General Multi-Step Abundancy-Gap Lemmas (Lemmas 2.1 - 2.3):
         - Step 0:  z < 2 * d * M₀
         - Step 1:  r < 2 * (d + 1) * M₀  and  z < 2 * d * M₀ * (r - 1) < 4 * d * (d + 1) * M₀^2
         - Step 2:  z < 1536 * M₀^4  (for t = 2, d = 2)
       Including automatic prime-power component extraction (`component_extract_prime`,
       `component_extract_two`) from `P_* ∣ sigma M`.

    2. Zelinsky's Mutual-Divisibility Lemma & Acquaah-Konyagin (Lemmas 1.1 & 1.2):
         - `zelinsky_lemma1`: odd primes p, q with q ∣ p^2 + p + 1 implies ¬ p ∣ q + 1.
         - `acquaah_konyagin_from_reduction`: q^3 < 3 * N.

    3. Theorem 1 (Second-Largest Prime Factor, beating Zelinsky 2019's (2N)^(1/5)):
         For every odd perfect number N with two largest prime factors Q < P:
           Q^21 < 24576 * N^4   (i.e. Q < 1.62 * N^(4/21) = 1.62 * N^(1/5 - 1/105)).

    4. Theorem 2 (Top-Two Product, beating Zelinsky 2019's 6^(1/4) * N^(1/2)):
         For every odd perfect number N with two largest prime factors Q < P:
           (P * Q)^25 < 5^25 * N^12   (sharp bottleneck: < 4.16 * N^(12/25) = 4.16 * N^(1/2 - 1/50)).

    5. Theorem 3 (Third-Largest and All j-th Largest Prime Factors, j ≥ 3,
                  beating Bibby-Vyncke-Zelinsky 2021's (2N)^(1/6) and N^(1/(2j))):
         For every odd perfect number N = S * M (M > 1) where S is the product of the
         j ≥ 3 largest prime-power components (all primes ≥ R):
           R^(4*j + 1) < 16 * j * (j + 1) * N^2   (and R^(4*j + 1) < 2^(4*j + 1) * N^2).
         Specializations:
           - j = 3:  R^13 < 192 * N^2   (R < 1.50 * N^(2/13) = 1.50 * N^(1/6 - 1/78))
           - j = 4:  R^17 < 320 * N^2   (R < 1.41 * N^(2/17))

  Zero external dependencies (pure Lean 4 core + Init), zero `sorry`s,
  standard axioms only.
-/

namespace SecondLargestPrime

/-! =========================================================================
    SECTION 1: ELEMENTARY NUMBER THEORY PRIMITIVES & COMPONENT EXTRACTION
    ========================================================================= -/

def IsPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

def divs (n : Nat) : List Nat :=
  (List.range (n + 1)).filter (fun d => d ≥ 1 && n % d == 0)

/-- Sum of positive divisors of n. -/
def sigma (n : Nat) : Nat :=
  listSum (divs n)

/-- Odd perfect number predicate. -/
def IsOddPerfect (N : Nat) : Prop :=
  0 < N ∧ N % 2 = 1 ∧ sigma N = 2 * N

/-- Geometric sum 1 + p + p^2 + ... + p^e. -/
def sigmaPow (p : Nat) : Nat → Nat
  | 0 => 1
  | e + 1 => sigmaPow p e + p ^ (e + 1)

theorem sigmaPow_zero (p : Nat) : sigmaPow p 0 = 1 := rfl
theorem sigmaPow_succ (p e : Nat) : sigmaPow p (e + 1) = sigmaPow p e + p ^ (e + 1) := rfl
theorem sigmaPow_one (p : Nat) : sigmaPow p 1 = 1 + p := by simp [sigmaPow]
theorem sigmaPow_two (p : Nat) : sigmaPow p 2 = 1 + p + p ^ 2 := by simp [sigmaPow]

theorem sigmaPow_pos (p e : Nat) : 0 < sigmaPow p e := by
  induction e with
  | zero => simp [sigmaPow]
  | succ e ih => rw [sigmaPow_succ]; omega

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

theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  rcases hp.2 _ (Nat.gcd_dvd_left p a) with h1 | hp'
  · right; exact Nat.Coprime.dvd_of_dvd_mul_left h1 h
  · left; rw [← hp']; exact Nat.gcd_dvd_right p a

theorem prime_dvd_pow {p a k : Nat} (hp : IsPrime p) (h : p ∣ a ^ k) : p ∣ a := by
  induction k with
  | zero =>
    have hle : p ≤ 1 := Nat.le_of_dvd (by decide : 0 < 1) (by simpa using h)
    have := hp.1; omega
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rcases prime_dvd_mul hp h with h1 | h2
    · exact ih h1
    · exact h2

theorem prime_eq_of_dvd_prime {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (h : p ∣ q) :
    p = q := by
  rcases hq.2 p h with h1 | heq
  · exfalso; have := hp.1; omega
  · exact heq

theorem prime_coprime_of_ne {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q) :
    Nat.gcd p q = 1 := by
  rcases hp.2 _ (Nat.gcd_dvd_left p q) with h1 | heq
  · exact h1
  · exfalso; exact hne (prime_eq_of_dvd_prime hp hq (heq ▸ Nat.gcd_dvd_right p q))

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
    have hpow : p ^ (e + 1) % p = 0 := Nat.mod_eq_zero_of_dvd (by rw [Nat.pow_succ]; exact Nat.dvd_mul_left p _)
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
    have hp1 : p ^ (2 * b + 1) % 2 = 1 := by
      have hgen : ∀ k, p ^ k % 2 = 1 := by
        intro k; induction k with
        | zero => simp
        | succ k ihk => rw [Nat.pow_succ, Nat.mul_mod, ihk, hodd]
      exact hgen (2 * b + 1)
    have hp2 : p ^ (2 * b + 1 + 1) % 2 = 1 := by
      rw [Nat.pow_succ, Nat.mul_mod, hp1, hodd]
    omega

/-! List-sum helpers and multiplicativity of `sigma`. -/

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

theorem sigma_prime {p : Nat} (hp : IsPrime p) : sigma p = p + 1 := by
  have := sigma_prime_pow hp 1
  simp only [Nat.pow_one, sigmaPow_one] at this
  omega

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

/-- For any `n > 1`, `n < sigma n` (since `1` and `n` are distinct positive divisors of `n`). -/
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
          | tail _ h => have := ihr h; omega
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

/-- Every proper unitary divisor `M` of an odd perfect number `N = M * B` (`B > 1`)
    is strictly deficient: `sigma M < 2 * M`. -/
theorem proper_divisor_deficient {N M B : Nat}
    (hperf : IsOddPerfect N) (hM : 0 < M) (hB : 1 < B)
    (hfac : N = M * B) (hcop : Nat.gcd M B = 1) :
    sigma M < 2 * M := by
  have hsig_N : sigma M * sigma B = 2 * (M * B) := by
    rw [← sigma_mul_coprime hM (by omega) hcop, ← hfac]; exact hperf.2.2
  have hB_lt : B < sigma B := sigma_gt_self hB
  have hmul : sigma M * B < 2 * M * B := by
    calc sigma M * B < sigma M * sigma B := Nat.mul_lt_mul_of_pos_left hB_lt (sigma_pos hM)
      _ = 2 * (M * B) := hsig_N
      _ = 2 * M * B := by ac_rfl
  exact Nat.lt_of_mul_lt_mul_right hmul

/-- Every integer `n ≥ 2` has a prime factor `p ∣ n`. -/
theorem exists_prime_dvd {n : Nat} (hn : 2 ≤ n) : ∃ p, IsPrime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hp : IsPrime n
    · exact ⟨n, hp, Nat.dvd_refl n⟩
    · have hcomp : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        unfold IsPrime at hp
        have hnot : ¬ ∀ d, d ∣ n → d = 1 ∨ d = n := fun h => hp ⟨hn, h⟩
        -- Decidable search on range n:
        have hex : ∃ d ∈ List.range n, 2 ≤ d ∧ d ∣ n := by
          by_cases h : (List.range n).any (fun d => decide (2 ≤ d) && (n % d == 0)) = true
          · rcases List.any_eq_true.mp h with ⟨d, hd_mem, hd_cond⟩
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd_cond
            exact ⟨d, hd_mem, hd_cond.1, Nat.dvd_of_mod_eq_zero hd_cond.2⟩
          · exfalso
            apply hnot; intro d hd
            have hd_pos : 0 < d := by
              rcases Nat.eq_zero_or_pos d with rfl | h0; (· rcases hd with ⟨k, hk⟩; simp at hk; omega); exact h0
            have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hd
            by_cases h1 : d = 1
            · exact Or.inl h1
            · by_cases h2 : d = n
              · exact Or.inr h2
              · exfalso; apply h
                rw [List.any_eq_true]
                exact ⟨d, List.mem_range.mpr (by omega), by
                  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
                  exact ⟨by omega, Nat.mod_eq_zero_of_dvd hd⟩⟩
        rcases hex with ⟨d, hd_mem, hd2, hdn⟩
        have hlt : d < n := List.mem_range.mp hd_mem
        exact ⟨d, hdn, by omega, by omega⟩
      rcases hcomp with ⟨d, hdn, hd1, hdn_ne⟩
      have hd_pos : 0 < d := by
        rcases Nat.eq_zero_or_pos d with rfl | h0; (· rcases hdn with ⟨k, hk⟩; simp at hk; omega); exact h0
      have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hdn
      rcases ih d (by omega) (by omega) with ⟨p, hpp, hpd⟩
      exact ⟨p, hpp, Nat.dvd_trans hpd hdn⟩

/-- Extract the exact prime-power component `p^e ∥ n` for any prime `p ∣ n` (`0 < n`). -/
theorem extract_prime_pow {p n : Nat} (hp : IsPrime p) (hn : 0 < n) (hd : p ∣ n) :
    ∃ e m, 1 ≤ e ∧ 0 < m ∧ n = p ^ e * m ∧ Nat.gcd (p ^ e) m = 1 ∧ ¬ p ∣ m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases hd with ⟨k, hk⟩
    have hk_pos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | h0; (· simp at hk; omega); exact h0
    have hk_lt : k < n := by
      have hp2 : 2 ≤ p := hp.1
      calc k = 1 * k := (Nat.one_mul k).symm
        _ < p * k := Nat.mul_lt_mul_of_pos_right (by omega) hk_pos
        _ = n := hk.symm
    by_cases hpk : p ∣ k
    · rcases ih k hk_lt hk_pos hpk with ⟨e, m, he, hm, hkm, hcop, hnd⟩
      refine ⟨e + 1, m, by omega, hm, ?_, ?_, hnd⟩
      · calc n = p * k := hk
          _ = p * (p ^ e * m) := by rw [hkm]
          _ = (p ^ e * p) * m := by ac_rfl
          _ = p ^ (e + 1) * m := by rw [Nat.pow_succ]
      · exact Nat.Coprime.pow_left (e + 1) (prime_coprime_of_not_dvd hp hnd)
    · refine ⟨1, k, by omega, hk_pos, by simpa using hk, ?_, hpk⟩
      exact Nat.Coprime.pow_left 1 (prime_coprime_of_not_dvd hp hpk)

/-- Prime-power component extraction from `P_* ∣ sigma M`:
    for any prime `P_*` dividing `sigma M` (`0 < M`), there exists a prime-power
    component `r^e ∥ M` (`e ≥ 1`) such that `P_* ∣ sigmaPow r e` and `M = M₀ * r^e`
    with `gcd M₀ (r^e) = 1`. -/
theorem component_extract_prime {P_star M : Nat}
    (hP : IsPrime P_star) (hM : 0 < M) (hdvd : P_star ∣ sigma M) :
    ∃ r e M₀, IsPrime r ∧ 1 ≤ e ∧ 0 < M₀ ∧ M = M₀ * r ^ e ∧
      Nat.gcd M₀ (r ^ e) = 1 ∧ ¬ r ∣ M₀ ∧ P_star ∣ sigmaPow r e := by
  induction M using Nat.strongRecOn with
  | ind M ih =>
    by_cases hM1 : M = 1
    · exfalso; subst hM1; rw [sigma_one] at hdvd
      have := Nat.le_of_dvd (by decide : 0 < 1) hdvd; have := hP.1; omega
    · rcases exists_prime_dvd (by omega : 2 ≤ M) with ⟨r, hr, hrM⟩
      rcases extract_prime_pow hr hM hrM with ⟨e, m, he, hm, hMm, hcop, hnd⟩
      have hsig : sigma M = sigmaPow r e * sigma m := by
        rw [hMm, sigma_mul_coprime (Nat.pow_pos (by have := hr.1; omega)) hm hcop, sigma_prime_pow hr e]
      rw [hsig] at hdvd
      rcases prime_dvd_mul hP hdvd with h1 | h2
      · exact ⟨r, e, m, hr, he, hm, by rw [hMm, Nat.mul_comm], Nat.Coprime.symm hcop, hnd, h1⟩
      · have hm_lt : m < M := by
          have hr2 : 2 ≤ r ^ e := by
            calc 2 ≤ r := hr.1
              _ = r ^ 1 := (Nat.pow_one r).symm
              _ ≤ r ^ e := Nat.pow_le_pow_right (by have := hr.1; omega) he
          calc m = 1 * m := (Nat.one_mul m).symm
            _ < r ^ e * m := Nat.mul_lt_mul_of_pos_right (by omega) hm
            _ = M := hMm.symm
        rcases ih m hm_lt hm h2 with ⟨r', e', m₀, hr', he', hm₀, hmm₀, hcop', hnd', hP_sig⟩
        have hne_rr' : r ≠ r' := by
          intro heq; subst heq
          apply hnd
          rw [hmm₀]
          exact Nat.dvd_trans ⟨r ^ (e' - 1), by rw [Nat.mul_comm, ← Nat.pow_succ]; exact congrArg (r ^ ·) (by omega)⟩
            (Nat.dvd_mul_left _ _)
        have hcop_rr' : Nat.gcd (r ^ e) (r' ^ e') = 1 :=
          Nat.Coprime.pow_left e (Nat.Coprime.pow_right e' (prime_coprime_of_ne hr hr' hne_rr'))
        refine ⟨r', e', r ^ e * m₀, hr', he', Nat.mul_pos (Nat.pow_pos (by have := hr.1; omega)) hm₀, ?_, ?_, ?_, hP_sig⟩
        · rw [hMm, hmm₀]; ac_rfl
        · exact Nat.Coprime.mul_left hcop_rr' hcop'
        · intro hdiv
          rcases prime_dvd_mul hr' hdiv with hdiv1 | hdiv2
          · exact hne_rr' (prime_eq_of_dvd_prime hr' hr (prime_dvd_pow hr' hdiv1)).symm
          · exact hnd' hdiv2

/-- Two-prime-factor component extraction:
    for primes `P₁, P₂` with `P₁ * P₂ ∣ sigma M` (`0 < M`), EITHER:
    - `t = 1`: a single component `r₁^e₁ ∥ M` has `P₁ * P₂ ∣ sigmaPow r₁ e₁`, OR
    - `t = 2`: two distinct components `r₁^e₁, r₂^e₂ ∥ M` with `r₁ < r₂` satisfy
      `M = M₀ * r₁^e₁ * r₂^e₂`, pairwise coprime, and each `sigmaPow r_i e_i` is divisible by `P₁` or `P₂`
      and `P₁ * P₂ ∣ sigmaPow r₁ e₁ * sigmaPow r₂ e₂`. -/
theorem component_extract_two {P₁ P₂ M : Nat}
    (hP₁ : IsPrime P₁) (hP₂ : IsPrime P₂) (hM : 0 < M) (hdvd : P₁ * P₂ ∣ sigma M) :
    (∃ r₁ e₁ M₀, IsPrime r₁ ∧ 1 ≤ e₁ ∧ 0 < M₀ ∧ M = M₀ * r₁ ^ e₁ ∧
      Nat.gcd M₀ (r₁ ^ e₁) = 1 ∧ ¬ r₁ ∣ M₀ ∧ P₁ * P₂ ∣ sigmaPow r₁ e₁) ∨
    (∃ r₁ e₁ r₂ e₂ M₀, IsPrime r₁ ∧ IsPrime r₂ ∧ r₁ < r₂ ∧ 1 ≤ e₁ ∧ 1 ≤ e₂ ∧ 0 < M₀ ∧
      M = M₀ * r₁ ^ e₁ * r₂ ^ e₂ ∧
      Nat.gcd M₀ (r₁ ^ e₁) = 1 ∧ Nat.gcd M₀ (r₂ ^ e₂) = 1 ∧ Nat.gcd (r₁ ^ e₁) (r₂ ^ e₂) = 1 ∧
      ¬ r₁ ∣ M₀ ∧ ¬ r₂ ∣ M₀ ∧
      (P₁ ∣ sigmaPow r₁ e₁ ∨ P₂ ∣ sigmaPow r₁ e₁) ∧
      (P₁ ∣ sigmaPow r₂ e₂ ∨ P₂ ∣ sigmaPow r₂ e₂) ∧
      P₁ * P₂ ∣ sigmaPow r₁ e₁ * sigmaPow r₂ e₂) := by
  have hP₁_dvd : P₁ ∣ sigma M := Nat.dvd_trans (Nat.dvd_mul_right P₁ P₂) hdvd
  rcases component_extract_prime hP₁ hM hP₁_dvd with ⟨r₁, e₁, M₁, hr₁, he₁, hM₁, hMM₁, hcop₁, hnd₁, hP₁_r₁⟩
  have hsigM : sigma M = sigma M₁ * sigmaPow r₁ e₁ := by
    rw [hMM₁, sigma_mul_coprime hM₁ (Nat.pow_pos (by have := hr₁.1; omega)) hcop₁, sigma_prime_pow hr₁ e₁]
  rw [hsigM] at hdvd
  rcases hP₁_r₁ with ⟨s₁, hs₁⟩
  rw [hs₁] at hdvd
  have hP₂_dvd : P₂ ∣ sigma M₁ * s₁ := by
    have h1 : P₁ * P₂ ∣ P₁ * (sigma M₁ * s₁) := by
      calc P₁ * P₂ ∣ sigma M₁ * (P₁ * s₁) := hdvd
        _ = P₁ * (sigma M₁ * s₁) := by ac_rfl
    exact (Nat.mul_dvd_mul_iff_left (by have := hP₁.1; omega)).mp h1
  rcases prime_dvd_mul hP₂ hP₂_dvd with hP₂_M₁ | hP₂_s₁
  · right
    rcases component_extract_prime hP₂ hM₁ hP₂_M₁ with ⟨r₂, e₂, M₀, hr₂, he₂, hM₀, hM₁M₀, hcop₂, hnd₂, hP₂_r₂⟩
    have hne : r₁ ≠ r₂ := by
      intro heq; subst heq; apply hnd₁; rw [hM₁M₀]
      exact Nat.dvd_trans ⟨r₁ ^ (e₂ - 1), by rw [Nat.mul_comm, ← Nat.pow_succ]; exact congrArg (r₁ ^ ·) (by omega)⟩
        (Nat.dvd_mul_left _ _)
    have hcop_M₀_r₁ : Nat.gcd M₀ (r₁ ^ e₁) = 1 := by
      rw [hM₁M₀] at hcop₁
      exact (Nat.coprime_mul_iff_left.mp hcop₁).1
    have hcop_r₁_r₂ : Nat.gcd (r₁ ^ e₁) (r₂ ^ e₂) = 1 :=
      Nat.Coprime.pow_left e₁ (Nat.Coprime.pow_right e₂ (prime_coprime_of_ne hr₁ hr₂ hne))
    have hnd_r₁_M₀ : ¬ r₁ ∣ M₀ := fun h => hnd₁ (by rw [hM₁M₀]; exact Nat.dvd_trans h (Nat.dvd_mul_right _ _))
    have hprod_dvd : P₁ * P₂ ∣ sigmaPow r₁ e₁ * sigmaPow r₂ e₂ :=
      Nat.mul_dvd_mul ⟨s₁, hs₁⟩ hP₂_r₂
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨r₁, e₁, r₂, e₂, M₀, hr₁, hr₂, hlt, he₁, he₂, hM₀,
        by rw [hMM₁, hM₁M₀]; ac_rfl, hcop_M₀_r₁, hcop₂, hcop_r₁_r₂, hnd_r₁_M₀, hnd₂,
        Or.inl ⟨s₁, hs₁⟩, Or.inr hP₂_r₂, hprod_dvd⟩
    · exact ⟨r₂, e₂, r₁, e₁, M₀, hr₂, hr₁, hgt, he₂, he₁, hM₀,
        by rw [hMM₁, hM₁M₀], hcop₂, hcop_M₀_r₁, Nat.Coprime.symm hcop_r₁_r₂, hnd₂, hnd_r₁_M₀,
        Or.inr hP₂_r₂, Or.inl ⟨s₁, hs₁⟩, by rw [Nat.mul_comm (sigmaPow r₂ e₂)]; exact hprod_dvd⟩
  · left
    rcases hP₂_s₁ with ⟨t₁, ht₁⟩
    exact ⟨r₁, e₁, M₁, hr₁, he₁, hM₁, hMM₁, hcop₁, hnd₁, ⟨t₁, by rw [hs₁, ht₁]; ac_rfl⟩⟩

/-! =========================================================================
    SECTION 2: GENERAL MULTI-STEP ABUNDANCY-GAP LEMMAS (LEMMAS 2.1 - 2.3)
    ========================================================================= -/

/-- Telescoping bound: for `z ≥ 1` and `d ≥ 1`, `z^d - (z - 1)^d ≤ d * z^(d - 1)`,
    and equivalently `z^d ≤ (z - 1)^d + d * z^(d - 1)`. -/
theorem pow_le_pred_pow_add {z d : Nat} (hz : 1 ≤ z) (hd : 1 ≤ d) :
    z ^ d ≤ (z - 1) ^ d + d * z ^ (d - 1) := by
  induction d with
  | zero => omega
  | succ d ih =>
    cases d with
    | zero => simp; omega
    | succ d =>
      have hih := ih (by omega)
      have hsub : (d + 1 + 1) - 1 = d + 1 := by omega
      have hsub' : (d + 1) - 1 = d := by omega
      rw [hsub]
      rw [hsub'] at hih
      have h1 : z ^ (d + 1 + 1) = z * z ^ (d + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have h2 : (z - 1) ^ (d + 1 + 1) = (z - 1) * (z - 1) ^ (d + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have h3 : z * (z - 1) ^ (d + 1) = (z - 1) * (z - 1) ^ (d + 1) + (z - 1) ^ (d + 1) := by
        calc z * (z - 1) ^ (d + 1) = ((z - 1) + 1) * (z - 1) ^ (d + 1) :=
              congrArg (· * (z - 1) ^ (d + 1)) (by omega)
          _ = (z - 1) * (z - 1) ^ (d + 1) + (z - 1) ^ (d + 1) := by rw [Nat.add_mul, Nat.one_mul]
      have h4 : (z - 1) ^ (d + 1) ≤ z ^ (d + 1) := Nat.pow_le_pow_left (by omega) (d + 1)
      have h5 : z * ((d + 1) * z ^ d) = (d + 1) * z ^ (d + 1) := by
        rw [Nat.pow_succ]; ac_rfl
      have h6 : z * z ^ (d + 1) ≤ z * ((z - 1) ^ (d + 1) + (d + 1) * z ^ d) :=
        Nat.mul_le_mul_left z hih
      rw [Nat.mul_add, h3, h5] at h6
      have h7 : (d + 1 + 1) * z ^ (d + 1) = z ^ (d + 1) + (d + 1) * z ^ (d + 1) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [h1, h2, h7]
      omega

/-- For any odd prime power `p^a` with `p ≥ z ≥ 2`, `sigma(p^a) * (z - 1) < p^a * z`. -/
theorem sigma_prime_pow_ratio_lt {p a z : Nat} (hp : IsPrime p) (hz : 2 ≤ z) (hpz : z ≤ p) :
    sigma (p ^ a) * (z - 1) < p ^ a * z := by
  rw [sigma_prime_pow hp a]
  have h1 : sigmaPow p a * (p - 1) < p ^ a * p := sigmaPow_lt_ratio (by omega)
  have h2 : (z - 1) * p ≤ z * (p - 1) := by
    have : z * (p - 1) + z = z * p := by
      have : z * (p - 1 + 1) = z * p := by rw [Nat.sub_add_cancel (by omega)]
      rw [Nat.mul_add, Nat.mul_one] at this; exact this
    have : (z - 1) * p + p = z * p := by
      have : (z - 1 + 1) * p = z * p := by rw [Nat.sub_add_cancel (by omega)]
      rw [Nat.add_mul, Nat.one_mul] at this; exact this
    omega
  have h3 : (p - 1) * (sigmaPow p a * (z - 1)) < (p - 1) * (p ^ a * z) := by
    calc (p - 1) * (sigmaPow p a * (z - 1))
        = (sigmaPow p a * (p - 1)) * (z - 1) := by ac_rfl
      _ < (p ^ a * p) * (z - 1) := Nat.mul_lt_mul_of_pos_right h1 (by omega)
      _ = p ^ a * ((z - 1) * p) := by ac_rfl
      _ ≤ p ^ a * (z * (p - 1)) := Nat.mul_le_mul_left _ h2
      _ = (p - 1) * (p ^ a * z) := by ac_rfl
  exact Nat.lt_of_mul_lt_mul_left h3

/-- Combining two coprime blocks with ratio bounds `sigma A * (z - 1)^d1 < A * z^d1`
    and `sigma B * (z - 1)^d2 < B * z^d2`. -/
theorem block_ratio_mul {A B z d1 d2 : Nat}
    (hA : 0 < A) (hB : 0 < B) (hcop : Nat.gcd A B = 1)
    (h1 : sigma A * (z - 1) ^ d1 < A * z ^ d1)
    (h2 : sigma B * (z - 1) ^ d2 < B * z ^ d2) :
    sigma (A * B) * (z - 1) ^ (d1 + d2) < (A * B) * z ^ (d1 + d2) := by
  rw [sigma_mul_coprime hA hB hcop, Nat.pow_add, Nat.pow_add]
  calc (sigma A * sigma B) * ((z - 1) ^ d1 * (z - 1) ^ d2)
      = (sigma A * (z - 1) ^ d1) * (sigma B * (z - 1) ^ d2) := by ac_rfl
    _ < (A * z ^ d1) * (B * z ^ d2) := Nat.mul_lt_mul_of_lt_of_lt h1 h2
    _ = (A * B) * (z ^ d1 * z ^ d2) := by ac_rfl

/-- Lemma 2.1 (Telescoping Step-0 Abundancy Gap):
    If `N = M₀ * B` is odd perfect with `gcd M₀ B = 1`, `M₀ ≥ 1`, `B > 1`, and
    `sigma B * (z - 1)^d < B * z^d` (`d ≥ 1`, `z ≥ 2`), then `z < 2 * d * M₀`. -/
theorem abundancy_gap_step0 {N M₀ B z d : Nat}
    (hperf : IsOddPerfect N) (hM₀ : 0 < M₀) (hB : 1 < B) (hd : 1 ≤ d) (hz : 2 ≤ z)
    (hfac : N = M₀ * B) (hcop : Nat.gcd M₀ B = 1)
    (hB_rat : sigma B * (z - 1) ^ d < B * z ^ d) :
    z < 2 * d * M₀ := by
  have hdef : sigma M₀ ≤ 2 * M₀ - 1 := by
    have := proper_divisor_deficient hperf hM₀ hB hfac hcop; omega
  have hsig_N : sigma M₀ * sigma B = 2 * (M₀ * B) := by
    rw [← sigma_mul_coprime hM₀ (by omega) hcop, ← hfac]; exact hperf.2.2
  have hmul : B * (2 * M₀ * (z - 1) ^ d) < B * (sigma M₀ * z ^ d) := by
    calc B * (2 * M₀ * (z - 1) ^ d)
        = (2 * (M₀ * B)) * (z - 1) ^ d := by ac_rfl
      _ = (sigma M₀ * sigma B) * (z - 1) ^ d := by rw [← hsig_N]
      _ = sigma M₀ * (sigma B * (z - 1) ^ d) := by ac_rfl
      _ < sigma M₀ * (B * z ^ d) := Nat.mul_lt_mul_of_pos_left hB_rat (sigma_pos hM₀)
      _ = B * (sigma M₀ * z ^ d) := by ac_rfl
  have hineq : 2 * M₀ * (z - 1) ^ d < sigma M₀ * z ^ d := Nat.lt_of_mul_lt_mul_left hmul
  have hle : sigma M₀ * z ^ d ≤ (2 * M₀ - 1) * z ^ d := Nat.mul_le_mul_right _ hdef
  have hstrict : 2 * M₀ * (z - 1) ^ d < (2 * M₀ - 1) * z ^ d := Nat.lt_of_lt_of_le hineq hle
  have hsub : (2 * M₀ - 1) * z ^ d + z ^ d = 2 * M₀ * z ^ d := by
    have : (2 * M₀ - 1 + 1) * z ^ d = 2 * M₀ * z ^ d := by rw [Nat.sub_add_cancel (by omega)]
    rw [Nat.add_mul, Nat.one_mul] at this; exact this
  have hgap : z ^ d + 2 * M₀ * (z - 1) ^ d < 2 * M₀ * z ^ d := by omega
  have htele := pow_le_pred_pow_add (by omega : 1 ≤ z) hd
  have htele2 : 2 * M₀ * z ^ d ≤ 2 * M₀ * (z - 1) ^ d + 2 * M₀ * (d * z ^ (d - 1)) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ htele
  have hzd : z ^ d < 2 * d * M₀ * z ^ (d - 1) := by
    have heq : 2 * M₀ * (d * z ^ (d - 1)) = 2 * d * M₀ * z ^ (d - 1) := by ac_rfl
    omega
  have hpow : z ^ d = z * z ^ (d - 1) := by
    calc z ^ d = z ^ ((d - 1) + 1) := congrArg (z ^ ·) (by omega)
      _ = z ^ (d - 1) * z := Nat.pow_succ z (d - 1)
      _ = z * z ^ (d - 1) := Nat.mul_comm _ _
  rw [hpow] at hzd
  exact Nat.lt_of_mul_lt_mul_right hzd

/-- Lemma 2.2 (1-Step Abundancy Gap, Arbitrary `d ≥ 2`):
    If `N = M₀ * r^e * B` is odd perfect (pairwise coprime), `r ≥ 3` is an odd prime,
    `e ≥ 1`, `P_* ≥ z > r` with `P_* ∣ sigmaPow r e`, and `sigma B * (z - 1)^d < B * z^d` (`d ≥ 2`),
    then `r < 2 * (d + 1) * M₀`, `z < 2 * d * M₀ * (r - 1)`, and `z < 4 * d * (d + 1) * M₀^2`. -/
theorem abundancy_gap_step1 {N M₀ r e B P_star z d : Nat}
    (hperf : IsOddPerfect N) (hM₀ : 0 < M₀) (hB : 1 < B) (hd : 2 ≤ d)
    (hr : IsPrime r) (hr3 : 3 ≤ r) (he : 1 ≤ e)
    (hz : r < z) (hP_ge : z ≤ P_star) (hP_dvd : P_star ∣ sigmaPow r e)
    (hfac : N = M₀ * r ^ e * B)
    (hcop_Mr : Nat.gcd M₀ (r ^ e) = 1) (hcop_MB : Nat.gcd M₀ B = 1) (hcop_rB : Nat.gcd (r ^ e) B = 1)
    (hB_rat : sigma B * (z - 1) ^ d < B * z ^ d) :
    r < 2 * (d + 1) * M₀ ∧ z < 2 * d * M₀ * (r - 1) ∧ z < 4 * d * (d + 1) * M₀ ^ 2 := by
  have hr_pos : 0 < r := by omega
  have hre_pos : 0 < r ^ e := Nat.pow_pos hr_pos
  -- Step 0: r < 2 * (d + 1) * M₀ using block r^e * B (with d + 1 primes ≥ r)
  have hB_rat_r : sigma B * (r - 1) ^ d < B * r ^ d := by
    -- Since r < z, (r-1)/r < (z-1)/z, i.e. (r-1)*z < r*(z-1)
    have hrz : (r - 1) * z < r * (z - 1) := by
      have h1 : r * (z - 1) + r = r * z := by
        have : r * (z - 1 + 1) = r * z := by rw [Nat.sub_add_cancel (by omega)]
        rw [Nat.mul_add, Nat.mul_one] at this; exact this
      have h2 : (r - 1) * z + z = r * z := by
        have : (r - 1 + 1) * z = r * z := by rw [Nat.sub_add_cancel (by omega)]
        rw [Nat.add_mul, Nat.one_mul] at this; exact this
      omega
    have hpow_lt : (r - 1) ^ d * z ^ d < r ^ d * (z - 1) ^ d := by
      rw [← Nat.mul_pow, ← Nat.mul_pow]
      exact Nat.pow_lt_pow_left hrz (by omega)
    have hmul : (z - 1) ^ d * (sigma B * (r - 1) ^ d) < (z - 1) ^ d * (B * r ^ d) := by
      calc (z - 1) ^ d * (sigma B * (r - 1) ^ d)
          = (sigma B * (z - 1) ^ d) * (r - 1) ^ d := by ac_rfl
        _ < (B * z ^ d) * (r - 1) ^ d := Nat.mul_lt_mul_of_pos_right hB_rat (Nat.pow_pos (by omega))
        _ = B * ((r - 1) ^ d * z ^ d) := by ac_rfl
        _ < B * (r ^ d * (z - 1) ^ d) := Nat.mul_lt_mul_of_pos_left hpow_lt (by omega)
        _ = (z - 1) ^ d * (B * r ^ d) := by ac_rfl
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hr_rat : sigma (r ^ e) * (r - 1) ^ 1 < r ^ e * r ^ 1 := by
    simpa using sigma_prime_pow_ratio_lt hr (by omega : 2 ≤ r) (Nat.le_refl r)
  have hrB_rat : sigma (r ^ e * B) * (r - 1) ^ (1 + d) < (r ^ e * B) * r ^ (1 + d) :=
    block_ratio_mul hre_pos (by omega) hcop_rB hr_rat hB_rat_r
  have hr_lt : r < 2 * (d + 1) * M₀ := by
    have h1d : 1 + d = d + 1 := Nat.add_comm 1 d
    rw [h1d] at hrB_rat
    have hreB_gt1 : 1 < r ^ e * B := by
      calc 1 < B := hB
        _ = 1 * B := (Nat.one_mul B).symm
        _ ≤ r ^ e * B := Nat.mul_le_mul_right B hre_pos
    exact abundancy_gap_step0 hperf hM₀ hreB_gt1 (by omega) (by omega)
      (by rw [hfac, Nat.mul_assoc]) (Nat.Coprime.mul_right hcop_Mr hcop_MB) hrB_rat
  -- Step 1: non-equality sigma M₀ * r ≠ 2 * M₀ * (r - 1)
  have hne : sigma M₀ * r ≠ 2 * M₀ * (r - 1) := by
    intro heq
    have hr_dvd : r ∣ 2 * M₀ * (r - 1) := ⟨sigma M₀, by rw [← heq, Nat.mul_comm]⟩
    have hr_nd_2 : ¬ r ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
    have hr_nd_M₀ : ¬ r ∣ M₀ := by
      intro hd'
      have h1 : r ∣ Nat.gcd M₀ (r ^ e) :=
        Nat.dvd_gcd hd' ⟨r ^ (e - 1), by rw [Nat.mul_comm, ← Nat.pow_succ]; exact congrArg (r ^ ·) (by omega)⟩
      rw [hcop_Mr] at h1
      have := Nat.le_of_dvd (by decide : 0 < 1) h1; omega
    have hr_nd_pred : ¬ r ∣ r - 1 := fun h => by have := Nat.le_of_dvd (by omega) h; omega
    rcases prime_dvd_mul hr hr_dvd with h2M | hpred
    · rcases prime_dvd_mul hr h2M with h2 | hM'
      · exact hr_nd_2 h2
      · exact hr_nd_M₀ hM'
    · exact hr_nd_pred hpred
  have hsig_N : sigma M₀ * sigmaPow r e * sigma B = 2 * (M₀ * r ^ e * B) := by
    have h1 : sigma (M₀ * r ^ e * B) = sigma (M₀ * r ^ e) * sigma B :=
      sigma_mul_coprime (Nat.mul_pos hM₀ hre_pos) (by omega) (Nat.Coprime.mul_left hcop_MB hcop_rB)
    have h2 : sigma (M₀ * r ^ e) = sigma M₀ * sigma (r ^ e) := sigma_mul_coprime hM₀ hre_pos hcop_Mr
    rw [← sigma_prime_pow hr e, ← h2, ← h1, ← hfac]
    exact hperf.2.2
  have hz_lt : z < 2 * d * M₀ * (r - 1) := by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · -- Case 1: sigma M₀ * r < 2 * M₀ * (r - 1)
      have hle : sigma M₀ * r ≤ 2 * M₀ * (r - 1) - 1 := by omega
      have hr_rat' : sigmaPow r e * (r - 1) < r ^ e * r := sigmaPow_lt_ratio (by omega)
      have hmul : (r ^ e * B) * (2 * M₀ * (r - 1) * (z - 1) ^ d) < (r ^ e * B) * (sigma M₀ * r * z ^ d) := by
        calc (r ^ e * B) * (2 * M₀ * (r - 1) * (z - 1) ^ d)
            = (2 * (M₀ * r ^ e * B)) * (r - 1) * (z - 1) ^ d := by ac_rfl
          _ = (sigma M₀ * sigmaPow r e * sigma B) * (r - 1) * (z - 1) ^ d := by rw [← hsig_N]
          _ = sigma M₀ * ((sigmaPow r e * (r - 1)) * (sigma B * (z - 1) ^ d)) := by ac_rfl
          _ < sigma M₀ * ((r ^ e * r) * (B * z ^ d)) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hr_rat' hB_rat) (sigma_pos hM₀)
          _ = (r ^ e * B) * (sigma M₀ * r * z ^ d) := by ac_rfl
      have hineq : 2 * M₀ * (r - 1) * (z - 1) ^ d < sigma M₀ * r * z ^ d := Nat.lt_of_mul_lt_mul_left hmul
      have hstrict : 2 * M₀ * (r - 1) * (z - 1) ^ d < (2 * M₀ * (r - 1) - 1) * z ^ d :=
        Nat.lt_of_lt_of_le hineq (Nat.mul_le_mul_right _ hle)
      have hA_pos : 1 ≤ 2 * M₀ * (r - 1) := by
        have : 1 ≤ M₀ * (r - 1) := Nat.mul_pos hM₀ (by omega); omega
      have hsub : (2 * M₀ * (r - 1) - 1) * z ^ d + z ^ d = 2 * M₀ * (r - 1) * z ^ d := by
        have : (2 * M₀ * (r - 1) - 1 + 1) * z ^ d = 2 * M₀ * (r - 1) * z ^ d := by rw [Nat.sub_add_cancel hA_pos]
        rw [Nat.add_mul, Nat.one_mul] at this; exact this
      have hgap : z ^ d + 2 * M₀ * (r - 1) * (z - 1) ^ d < 2 * M₀ * (r - 1) * z ^ d := by omega
      have htele := pow_le_pred_pow_add (by omega : 1 ≤ z) (by omega : 1 ≤ d)
      have htele2 : 2 * M₀ * (r - 1) * z ^ d ≤
          2 * M₀ * (r - 1) * (z - 1) ^ d + 2 * M₀ * (r - 1) * (d * z ^ (d - 1)) := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ htele
      have hzd : z ^ d < 2 * d * M₀ * (r - 1) * z ^ (d - 1) := by
        have heq : 2 * M₀ * (r - 1) * (d * z ^ (d - 1)) = 2 * d * M₀ * (r - 1) * z ^ (d - 1) := by ac_rfl
        omega
      have hpow : z ^ d = z * z ^ (d - 1) := by
        calc z ^ d = z ^ ((d - 1) + 1) := congrArg (z ^ ·) (by omega)
          _ = z ^ (d - 1) * z := Nat.pow_succ z (d - 1)
          _ = z * z ^ (d - 1) := Nat.mul_comm _ _
      rw [hpow] at hzd
      exact Nat.lt_of_mul_lt_mul_right hzd
    · -- Case 2: sigma M₀ * r > 2 * M₀ * (r - 1)
      have hge : 2 * M₀ * (r - 1) + 1 ≤ sigma M₀ * r := by omega
      have hP_le : P_star ≤ sigmaPow r e := Nat.le_of_dvd (sigmaPow_pos r e) hP_dvd
      have hX_ge : 2 * z ≤ (r - 1) * sigmaPow r e := by
        calc 2 * z ≤ 2 * P_star := by omega
          _ ≤ (r - 1) * sigmaPow r e := Nat.mul_le_mul (by omega) hP_le
      have hre_z : r ^ (e + 1) * (z - 1) < (r - 1) * sigmaPow r e * z := by
        have hs := sigmaPow_mul_pred r e (by omega)
        let X := (r - 1) * sigmaPow r e
        have hX1 : r ^ (e + 1) = X + 1 := hs.symm
        rw [hX1]
        change (X + 1) * (z - 1) < X * z
        have h1 : X * (z - 1) + X = X * z := by
          have : X * (z - 1 + 1) = X * z := by rw [Nat.sub_add_cancel (by omega)]
          rw [Nat.mul_add, Nat.mul_one] at this; exact this
        rw [Nat.add_mul, Nat.one_mul]; omega
      have hB_ge : B < sigma B := sigma_gt_self hB
      have hmul : (r ^ e * B) * (sigma M₀ * r * (z - 1)) < (r ^ e * B) * (2 * M₀ * (r - 1) * z) := by
        calc (r ^ e * B) * (sigma M₀ * r * (z - 1))
            = sigma M₀ * ((r ^ (e + 1) * (z - 1)) * B) := by rw [Nat.pow_succ]; ac_rfl
          _ < sigma M₀ * (((r - 1) * sigmaPow r e * z) * sigma B) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hre_z hB_ge) (sigma_pos hM₀)
          _ = (sigma M₀ * sigmaPow r e * sigma B) * (r - 1) * z := by ac_rfl
          _ = (2 * (M₀ * r ^ e * B)) * (r - 1) * z := by rw [hsig_N]
          _ = (r ^ e * B) * (2 * M₀ * (r - 1) * z) := by ac_rfl
      have hlow : sigma M₀ * r * (z - 1) < 2 * M₀ * (r - 1) * z := Nat.lt_of_mul_lt_mul_left hmul
      have hlow2 : (2 * M₀ * (r - 1) + 1) * (z - 1) < 2 * M₀ * (r - 1) * z :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hge) hlow
      have hA_z : 2 * M₀ * (r - 1) * (z - 1) + 2 * M₀ * (r - 1) = 2 * M₀ * (r - 1) * z := by
        have : 2 * M₀ * (r - 1) * (z - 1 + 1) = 2 * M₀ * (r - 1) * z := by rw [Nat.sub_add_cancel (by omega)]
        rw [Nat.mul_add, Nat.mul_one] at this; exact this
      rw [Nat.add_mul, Nat.one_mul] at hlow2
      have hle2 : z ≤ 2 * M₀ * (r - 1) := by omega
      have hmul_d : 2 * M₀ * (r - 1) < 2 * d * M₀ * (r - 1) := by
        have hpos : 0 < 2 * M₀ * (r - 1) := Nat.mul_pos (by omega) (by omega)
        calc 2 * M₀ * (r - 1) = 1 * (2 * M₀ * (r - 1)) := (Nat.one_mul _).symm
          _ < d * (2 * M₀ * (r - 1)) := Nat.mul_lt_mul_of_pos_right (by omega) hpos
          _ = 2 * d * M₀ * (r - 1) := by ac_rfl
      omega
  have hz_sq : z < 4 * d * (d + 1) * M₀ ^ 2 := by
    calc z < 2 * d * M₀ * (r - 1) := hz_lt
      _ ≤ 2 * d * M₀ * (2 * (d + 1) * M₀) := Nat.mul_le_mul_left _ (by omega)
      _ = 4 * d * (d + 1) * M₀ ^ 2 := by rw [Nat.pow_two]; grind
  exact ⟨hr_lt, hz_lt, hz_sq⟩

/-- Lemma 2.3 (2-Step Abundancy Gap for `t = 2`, `d = 2`):
    If `N = M₀ * r₁^e₁ * r₂^e₂ * B` is odd perfect (pairwise coprime),
    `3 ≤ r₁ < r₂ < z`, `P₁, P₂ ≥ z` with `P_i ∣ sigmaPow r_i e_i`, and
    `sigma B * (z - 1)^2 < B * z^2`, then `z < 1536 * M₀^4`. -/
theorem abundancy_gap_step2 {N M₀ r₁ e₁ r₂ e₂ B P₁ P₂ z : Nat}
    (hperf : IsOddPerfect N) (hM₀ : 0 < M₀) (hB : 1 < B)
    (hr₁ : IsPrime r₁) (hr₁3 : 3 ≤ r₁) (hr₂ : IsPrime r₂) (hr12 : r₁ < r₂)
    (he₁ : 1 ≤ e₁) (he₂ : 1 ≤ e₂)
    (hz : r₂ < z) (hP₁_ge : z ≤ P₁) (hP₂_ge : z ≤ P₂)
    (hP₁_dvd : P₁ ∣ sigmaPow r₁ e₁) (hP₂_dvd : P₂ ∣ sigmaPow r₂ e₂)
    (hfac : N = M₀ * r₁ ^ e₁ * r₂ ^ e₂ * B)
    (hcop_Mr1 : Nat.gcd M₀ (r₁ ^ e₁) = 1) (hcop_Mr2 : Nat.gcd M₀ (r₂ ^ e₂) = 1)
    (hcop_MB : Nat.gcd M₀ B = 1) (hcop_r12 : Nat.gcd (r₁ ^ e₁) (r₂ ^ e₂) = 1)
    (hcop_r1B : Nat.gcd (r₁ ^ e₁) B = 1) (hcop_r2B : Nat.gcd (r₂ ^ e₂) B = 1)
    (hB_rat : sigma B * (z - 1) ^ 2 < B * z ^ 2) :
    z < 1536 * M₀ ^ 4 := by
  have hr₁_pos : 0 < r₁ := by omega
  have hr₂_pos : 0 < r₂ := by omega
  have hr1e_pos : 0 < r₁ ^ e₁ := Nat.pow_pos hr₁_pos
  have hr2e_pos : 0 < r₂ ^ e₂ := Nat.pow_pos hr₂_pos
  -- Step 0 + Step 1 via Lemma 2.2 with d = 3 on block (r₂^e₂ * B) and z' = r₂!
  have hB_rat_r2 : sigma B * (r₂ - 1) ^ 2 < B * r₂ ^ 2 := by
    have hrz : (r₂ - 1) * z < r₂ * (z - 1) := by
      have h1 : r₂ * (z - 1) + r₂ = r₂ * z := by
        have : r₂ * (z - 1 + 1) = r₂ * z := by rw [Nat.sub_add_cancel (by omega)]
        rw [Nat.mul_add, Nat.mul_one] at this; exact this
      have h2 : (r₂ - 1) * z + z = r₂ * z := by
        have : (r₂ - 1 + 1) * z = r₂ * z := by rw [Nat.sub_add_cancel (by omega)]
        rw [Nat.add_mul, Nat.one_mul] at this; exact this
      omega
    have hpow_lt : (r₂ - 1) ^ 2 * z ^ 2 < r₂ ^ 2 * (z - 1) ^ 2 := by
      rw [← Nat.mul_pow, ← Nat.mul_pow]; exact Nat.pow_lt_pow_left hrz (by omega)
    have hmul : (z - 1) ^ 2 * (sigma B * (r₂ - 1) ^ 2) < (z - 1) ^ 2 * (B * r₂ ^ 2) := by
      calc (z - 1) ^ 2 * (sigma B * (r₂ - 1) ^ 2)
          = (sigma B * (z - 1) ^ 2) * (r₂ - 1) ^ 2 := by ac_rfl
        _ < (B * z ^ 2) * (r₂ - 1) ^ 2 := Nat.mul_lt_mul_of_pos_right hB_rat (Nat.pow_pos (by omega))
        _ = B * ((r₂ - 1) ^ 2 * z ^ 2) := by ac_rfl
        _ < B * (r₂ ^ 2 * (z - 1) ^ 2) := Nat.mul_lt_mul_of_pos_left hpow_lt (by omega)
        _ = (z - 1) ^ 2 * (B * r₂ ^ 2) := by ac_rfl
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hr2_rat : sigma (r₂ ^ e₂) * (r₂ - 1) ^ 1 < r₂ ^ e₂ * r₂ ^ 1 := by
    simpa using sigma_prime_pow_ratio_lt hr₂ (by omega : 2 ≤ r₂) (Nat.le_refl r₂)
  have hr2B_rat : sigma (r₂ ^ e₂ * B) * (r₂ - 1) ^ 3 < (r₂ ^ e₂ * B) * r₂ ^ 3 := by
    have := block_ratio_mul hr2e_pos (by omega) hcop_r2B hr2_rat hB_rat_r2
    simpa using this
  have hr2B_gt1 : 1 < r₂ ^ e₂ * B := by
    calc 1 < B := hB
      _ = 1 * B := (Nat.one_mul B).symm
      _ ≤ r₂ ^ e₂ * B := Nat.mul_le_mul_right B hr2e_pos
  have hstep1 := abundancy_gap_step1 hperf hM₀ hr2B_gt1 (by decide : 2 ≤ 3)
    hr₁ hr₁3 he₁ hr12 (by omega : r₂ ≤ P₁) hP₁_dvd
    (by rw [hfac, Nat.mul_assoc])
    hcop_Mr1 (Nat.Coprime.mul_right hcop_Mr2 hcop_MB) (Nat.Coprime.mul_right hcop_r12 hcop_r1B)
    hr2B_rat
  have hr₁_lt : r₁ < 8 * M₀ := by have := hstep1.1; omega
  have hr₂_lt : r₂ < 48 * M₀ ^ 2 := by have := hstep1.2.2; omega
  -- Step 2: non-equality sigma M₀ * (r₁ * r₂) ≠ 2 * M₀ * ((r₁ - 1) * (r₂ - 1))
  have hne2 : sigma M₀ * (r₁ * r₂) ≠ 2 * M₀ * ((r₁ - 1) * (r₂ - 1)) := by
    intro heq
    have hr2_dvd : r₂ ∣ 2 * M₀ * ((r₁ - 1) * (r₂ - 1)) :=
      ⟨sigma M₀ * r₁, by rw [← heq]; ac_rfl⟩
    have hr2_nd_2 : ¬ r₂ ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
    have hr2_nd_M₀ : ¬ r₂ ∣ M₀ := by
      intro hd'
      have h1 : r₂ ∣ Nat.gcd M₀ (r₂ ^ e₂) :=
        Nat.dvd_gcd hd' ⟨r₂ ^ (e₂ - 1), by rw [Nat.mul_comm, ← Nat.pow_succ]; exact congrArg (r₂ ^ ·) (by omega)⟩
      rw [hcop_Mr2] at h1; have := Nat.le_of_dvd (by decide : 0 < 1) h1; omega
    have hr2_nd_r1p : ¬ r₂ ∣ r₁ - 1 := fun h => by have := Nat.le_of_dvd (by omega) h; omega
    have hr2_nd_r2p : ¬ r₂ ∣ r₂ - 1 := fun h => by have := Nat.le_of_dvd (by omega) h; omega
    rcases prime_dvd_mul hr₂ hr2_dvd with h2M | hrp
    · rcases prime_dvd_mul hr₂ h2M with h2 | hM'
      · exact hr2_nd_2 h2
      · exact hr2_nd_M₀ hM'
    · rcases prime_dvd_mul hr₂ hrp with h1 | h2
      · exact hr2_nd_r1p h1
      · exact hr2_nd_r2p h2
  have hsig_N : sigma M₀ * sigmaPow r₁ e₁ * sigmaPow r₂ e₂ * sigma B = 2 * (M₀ * r₁ ^ e₁ * r₂ ^ e₂ * B) := by
    have h1 : sigma (M₀ * r₁ ^ e₁ * r₂ ^ e₂ * B) = sigma (M₀ * r₁ ^ e₁ * r₂ ^ e₂) * sigma B :=
      sigma_mul_coprime (Nat.mul_pos (Nat.mul_pos hM₀ hr1e_pos) hr2e_pos) (by omega)
        (Nat.Coprime.mul_left (Nat.Coprime.mul_left hcop_MB hcop_r1B) hcop_r2B)
    have h2 : sigma (M₀ * r₁ ^ e₁ * r₂ ^ e₂) = sigma (M₀ * r₁ ^ e₁) * sigma (r₂ ^ e₂) :=
      sigma_mul_coprime (Nat.mul_pos hM₀ hr1e_pos) hr2e_pos (Nat.Coprime.mul_left hcop_Mr2 hcop_r12)
    have h3 : sigma (M₀ * r₁ ^ e₁) = sigma M₀ * sigma (r₁ ^ e₁) :=
      sigma_mul_coprime hM₀ hr1e_pos hcop_Mr1
    rw [← sigma_prime_pow hr₁ e₁, ← sigma_prime_pow hr₂ e₂, ← h3, ← h2, ← h1, ← hfac]
    exact hperf.2.2
  have hz_lt : z < 4 * M₀ * (r₁ - 1) * (r₂ - 1) := by
    rcases Nat.lt_or_gt_of_ne hne2 with hlt | hgt
    · -- Case 1: sigma M₀ * (r₁ * r₂) < 2 * M₀ * ((r₁ - 1) * (r₂ - 1))
      let A := 2 * M₀ * ((r₁ - 1) * (r₂ - 1))
      have hle : sigma M₀ * (r₁ * r₂) ≤ A - 1 := by dsimp [A]; omega
      have hr1_rat' : sigmaPow r₁ e₁ * (r₁ - 1) < r₁ ^ e₁ * r₁ := sigmaPow_lt_ratio (by omega)
      have hr2_rat' : sigmaPow r₂ e₂ * (r₂ - 1) < r₂ ^ e₂ * r₂ := sigmaPow_lt_ratio (by omega)
      have hmul : (r₁ ^ e₁ * r₂ ^ e₂ * B) * (A * (z - 1) ^ 2) <
          (r₁ ^ e₁ * r₂ ^ e₂ * B) * (sigma M₀ * (r₁ * r₂) * z ^ 2) := by
        dsimp [A]
        calc (r₁ ^ e₁ * r₂ ^ e₂ * B) * (2 * M₀ * ((r₁ - 1) * (r₂ - 1)) * (z - 1) ^ 2)
            = (2 * (M₀ * r₁ ^ e₁ * r₂ ^ e₂ * B)) * (r₁ - 1) * (r₂ - 1) * (z - 1) ^ 2 := by ac_rfl
          _ = (sigma M₀ * sigmaPow r₁ e₁ * sigmaPow r₂ e₂ * sigma B) * (r₁ - 1) * (r₂ - 1) * (z - 1) ^ 2 := by rw [← hsig_N]
          _ = sigma M₀ * (((sigmaPow r₁ e₁ * (r₁ - 1)) * (sigmaPow r₂ e₂ * (r₂ - 1))) * (sigma B * (z - 1) ^ 2)) := by ac_rfl
          _ < sigma M₀ * (((r₁ ^ e₁ * r₁) * (r₂ ^ e₂ * r₂)) * (B * z ^ 2)) :=
              Nat.mul_lt_mul_of_pos_left
                (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hr1_rat' hr2_rat') hB_rat)
                (sigma_pos hM₀)
          _ = (r₁ ^ e₁ * r₂ ^ e₂ * B) * (sigma M₀ * (r₁ * r₂) * z ^ 2) := by ac_rfl
      have hineq : A * (z - 1) ^ 2 < sigma M₀ * (r₁ * r₂) * z ^ 2 := Nat.lt_of_mul_lt_mul_left hmul
      have hstrict : A * (z - 1) ^ 2 < (A - 1) * z ^ 2 :=
        Nat.lt_of_lt_of_le hineq (Nat.mul_le_mul_right _ hle)
      have hA_pos : 1 ≤ A := by
        dsimp [A]; have : 1 ≤ M₀ * ((r₁ - 1) * (r₂ - 1)) := Nat.mul_pos hM₀ (Nat.mul_pos (by omega) (by omega)); omega
      have hsub : (A - 1) * z ^ 2 + z ^ 2 = A * z ^ 2 := by
        have : (A - 1 + 1) * z ^ 2 = A * z ^ 2 := by rw [Nat.sub_add_cancel hA_pos]
        rw [Nat.add_mul, Nat.one_mul] at this; exact this
      have hgap : z ^ 2 + A * (z - 1) ^ 2 < A * z ^ 2 := by omega
      have htele := pow_le_pred_pow_add (by omega : 1 ≤ z) (by decide : 1 ≤ 2)
      have htele2 : A * z ^ 2 ≤ A * (z - 1) ^ 2 + A * (2 * z ^ 1) := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left A htele
      have hzd : z ^ 2 < 2 * A * z := by
        have heq : A * (2 * z ^ 1) = 2 * A * z := by rw [Nat.pow_one]; ac_rfl
        omega
      rw [Nat.pow_two] at hzd
      have hzA : z < 2 * A := Nat.lt_of_mul_lt_mul_right hzd
      dsimp [A] at hzA
      calc z < 2 * (2 * M₀ * ((r₁ - 1) * (r₂ - 1))) := hzA
        _ = 4 * M₀ * (r₁ - 1) * (r₂ - 1) := by grind
    · -- Case 2: sigma M₀ * (r₁ * r₂) > 2 * M₀ * ((r₁ - 1) * (r₂ - 1))
      let A := 2 * M₀ * ((r₁ - 1) * (r₂ - 1))
      have hge : A + 1 ≤ sigma M₀ * (r₁ * r₂) := by dsimp [A]; omega
      have hP1_le : P₁ ≤ sigmaPow r₁ e₁ := Nat.le_of_dvd (sigmaPow_pos r₁ e₁) hP₁_dvd
      have hP2_le : P₂ ≤ sigmaPow r₂ e₂ := Nat.le_of_dvd (sigmaPow_pos r₂ e₂) hP₂_dvd
      let X := (r₁ - 1) * sigmaPow r₁ e₁
      let Y := (r₂ - 1) * sigmaPow r₂ e₂
      have hX_ge : 2 * z ≤ X := by
        calc 2 * z ≤ 2 * P₁ := by omega
          _ ≤ (r₁ - 1) * sigmaPow r₁ e₁ := Nat.mul_le_mul (by omega) hP1_le
      have hY_ge : 2 * z ≤ Y := by
        calc 2 * z ≤ 2 * P₂ := by omega
          _ ≤ (r₂ - 1) * sigmaPow r₂ e₂ := Nat.mul_le_mul (by omega) hP2_le
      have hr12_ineq : r₁ ^ (e₁ + 1) * r₂ ^ (e₂ + 1) * (z - 1) < X * Y * z := by
        have hs1 := sigmaPow_mul_pred r₁ e₁ (by omega)
        have hs2 := sigmaPow_mul_pred r₂ e₂ (by omega)
        have hX1 : r₁ ^ (e₁ + 1) = X + 1 := hs1.symm
        have hY1 : r₂ ^ (e₂ + 1) = Y + 1 := hs2.symm
        rw [hX1, hY1]
        have hXY_ge : (X + Y) * z ≤ X * Y := by
          have h2 : 2 * ((X + Y) * z) ≤ 2 * (X * Y) := by
            have hA1 : X * (2 * z) ≤ X * Y := Nat.mul_le_mul_left X hY_ge
            have hB1 : (2 * z) * Y ≤ X * Y := Nat.mul_le_mul_right Y hX_ge
            have hsum : 2 * ((X + Y) * z) = X * (2 * z) + (2 * z) * Y := by grind
            omega
          omega
        have hsum_eq : (X + 1) * (Y + 1) * (z - 1) + (X + 1) * (Y + 1) = (X + 1) * (Y + 1) * z := by
          have : (X + 1) * (Y + 1) * (z - 1 + 1) = (X + 1) * (Y + 1) * z := by rw [Nat.sub_add_cancel (by omega)]
          rw [Nat.mul_add, Nat.mul_one] at this; exact this
        have hexp1 : (X + 1) * (Y + 1) * z = X * Y * z + (X + Y) * z + z := by grind
        have hexp2 : (X + 1) * (Y + 1) = X * Y + X + Y + 1 := by grind
        omega
      have hB_ge : B < sigma B := sigma_gt_self hB
      have hmul : (r₁ ^ e₁ * r₂ ^ e₂ * B) * (sigma M₀ * (r₁ * r₂) * (z - 1)) <
          (r₁ ^ e₁ * r₂ ^ e₂ * B) * (A * z) := by
        dsimp [A]
        calc (r₁ ^ e₁ * r₂ ^ e₂ * B) * (sigma M₀ * (r₁ * r₂) * (z - 1))
            = sigma M₀ * ((r₁ ^ (e₁ + 1) * r₂ ^ (e₂ + 1) * (z - 1)) * B) := by
              rw [Nat.pow_succ r₁, Nat.pow_succ r₂]; ac_rfl
          _ < sigma M₀ * ((X * Y * z) * sigma B) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hr12_ineq hB_ge) (sigma_pos hM₀)
          _ = (sigma M₀ * sigmaPow r₁ e₁ * sigmaPow r₂ e₂ * sigma B) * ((r₁ - 1) * (r₂ - 1)) * z := by
              dsimp [X, Y]; ac_rfl
          _ = (2 * (M₀ * r₁ ^ e₁ * r₂ ^ e₂ * B)) * ((r₁ - 1) * (r₂ - 1)) * z := by rw [hsig_N]
          _ = (r₁ ^ e₁ * r₂ ^ e₂ * B) * (2 * M₀ * ((r₁ - 1) * (r₂ - 1)) * z) := by ac_rfl
      have hlow : sigma M₀ * (r₁ * r₂) * (z - 1) < A * z := Nat.lt_of_mul_lt_mul_left hmul
      have hlow2 : (A + 1) * (z - 1) < A * z := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hge) hlow
      have hAz : A * (z - 1) + A = A * z := by
        have : A * (z - 1 + 1) = A * z := by rw [Nat.sub_add_cancel (by omega)]
        rw [Nat.mul_add, Nat.mul_one] at this; exact this
      rw [Nat.add_mul, Nat.one_mul] at hlow2
      have hzleA : z ≤ A := by omega
      have hA_pos : 0 < A := by
        dsimp [A]; exact Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
      dsimp [A] at hzleA hA_pos
      calc z ≤ 2 * M₀ * ((r₁ - 1) * (r₂ - 1)) := hzleA
        _ < 2 * (2 * M₀ * ((r₁ - 1) * (r₂ - 1))) := by omega
        _ = 4 * M₀ * (r₁ - 1) * (r₂ - 1) := by grind
  calc z < 4 * M₀ * (r₁ - 1) * (r₂ - 1) := hz_lt
    _ ≤ 4 * M₀ * (8 * M₀) * (48 * M₀ ^ 2) := by
        apply Nat.mul_le_mul
        · exact Nat.mul_le_mul_left _ (by omega)
        · omega
    _ = 1536 * M₀ ^ 4 := by
        have hM4 : M₀ ^ 4 = M₀ * M₀ * M₀ ^ 2 := by
          rw [show (4 : Nat) = 2 + 1 + 1 by decide, Nat.pow_succ, Nat.pow_succ]; ac_rfl
        rw [hM4]; grind

/-! =========================================================================
    SECTION 3: ZELINSKY LEMMA 1 & ACQUAAH-KONYAGIN (LEMMAS 1.1 & 1.2)
    ========================================================================= -/

/-- Lemma 1.1 (Zelinsky's Mutual-Divisibility Lemma):
    If `p, q ≥ 3` are odd integers (in particular odd primes) with `q ∣ p^2 + p + 1`,
    then `¬ p ∣ q + 1`. -/
theorem zelinsky_lemma1 {p q : Nat} (hp3 : 3 ≤ p) (hp_odd : p % 2 = 1)
    (hq3 : 3 ≤ q) (hq_odd : q % 2 = 1) (hdvd : q ∣ sigmaPow p 2) : ¬ p ∣ q + 1 := by
  intro hpq
  rcases hpq with ⟨m, hm⟩
  have hm_ge2 : 2 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | h0
    · omega
    · by_cases hm1 : m = 1
      · subst hm1; simp at hm; omega
      · omega
  have hsum : q ∣ p * (p + m + 1) := by
    have heq : sigmaPow p 2 + q = p * (p + m + 1) := by
      rw [sigmaPow_two, Nat.pow_two]; grind
    rw [← heq]; exact Nat.dvd_add hdvd (Nat.dvd_refl q)
  have hcop : Nat.gcd q p = 1 := by
    have h1 : Nat.gcd q p ∣ 1 := by
      have hq1 : Nat.gcd q p ∣ q + 1 := by rw [hm]; exact Nat.dvd_trans (Nat.gcd_dvd_right q p) (Nat.dvd_mul_right p m)
      have hq0 : Nat.gcd q p ∣ q := Nat.gcd_dvd_left q p
      exact (Nat.dvd_add_right hq0).mp hq1
    exact Nat.le_antisymm (Nat.le_of_dvd (by decide : 0 < 1) h1) (Nat.gcd_pos_of_pos_left p (by omega))
  have hq_dvd : q ∣ p + m + 1 := Nat.Coprime.dvd_of_dvd_mul_left hcop hsum
  have hle : q ≤ p + m + 1 := Nat.le_of_dvd (by omega) hq_dvd
  by_cases hm2 : m = 2
  · subst hm2
    by_cases hp3' : p = 3
    · subst hp3'
      have hq5 : q = 5 := by omega
      subst hq5
      have : sigmaPow 3 2 = 13 := by decide
      rw [this] at hdvd; rcases hdvd with ⟨k, hk⟩; omega
    · omega
  · have hm3 : 3 ≤ m := by omega
    have hmul : 2 * 2 ≤ (p - 1) * (m - 1) := Nat.mul_le_mul (by omega) (by omega)
    have hexp : (p - 1) * (m - 1) + p + m = p * m + 1 := by
      have hpm : ((p - 1) + 1) * ((m - 1) + 1) = p * m := by
        rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul] at hpm
      omega
    omega

/-- Lemma 1.2 (Acquaah-Konyagin `q^3 < 3 * N` in the critical `α = 1` branch):
    If `N = q * p^m * w^2` is odd perfect with `q ∣ sigma(p^m) = u * q`, `p^c ∣ q + 1`,
    `sigma(w^2) = v * p^(m - c)`, `c ≤ m`, `u` odd, then `q^3 < 3 * N`. -/
theorem acquaah_konyagin_alpha1 {N q p m w u v c : Nat}
    (hperf : IsOddPerfect N)
    (hq : IsPrime q) (hq3 : 3 ≤ q) (hp : IsPrime p) (hp3 : 3 ≤ p) (hw : 0 < w)
    (hfac : N = q * p ^ m * w ^ 2)
    (hcop_qp : q ≠ p) (hcop_qw : Nat.gcd q (w ^ 2) = 1) (hcop_pw : Nat.gcd (p ^ m) (w ^ 2) = 1)
    (hsig_p : sigmaPow p m = u * q) (hu_odd : u % 2 = 1)
    (hcm : c ≤ m) (hdvd_q1 : p ^ c ∣ q + 1) (hsig_w : sigma (w ^ 2) = v * p ^ (m - c)) :
    q ^ 3 < 3 * N := by
  have hp_pos : 0 < p := by omega
  have hpm_pos : 0 < p ^ m := Nat.pow_pos hp_pos
  have hw2_pos : 0 < w ^ 2 := Nat.pow_pos hw
  have hcop_qpm : Nat.gcd q (p ^ m) = 1 :=
    Nat.Coprime.pow_right m (prime_coprime_of_ne hq hp hcop_qp)
  have hsig_N : (q + 1) * (u * q) * (v * p ^ (m - c)) = 2 * (q * p ^ m * w ^ 2) := by
    have h1 := sigma_mul_coprime (Nat.mul_pos (by omega) hpm_pos) hw2_pos (Nat.Coprime.mul_left hcop_qw hcop_pw)
    have h2 := sigma_mul_coprime (by omega : 0 < q) hpm_pos hcop_qpm
    rw [sigma_prime hq, sigma_prime_pow hp m, hsig_p] at h2
    rw [h2, hsig_w] at h1
    rw [← h1, ← hfac]; exact hperf.2.2
  have hpm_split : p ^ m = p ^ c * p ^ (m - c) := by rw [← Nat.pow_add, Nat.add_sub_cancel' hcm]
  have h2w2 : 2 * w ^ 2 * p ^ c = u * v * (q + 1) := by
    have hmul : (q * p ^ (m - c)) * (2 * w ^ 2 * p ^ c) = (q * p ^ (m - c)) * (u * v * (q + 1)) := by
      calc (q * p ^ (m - c)) * (2 * w ^ 2 * p ^ c)
          = 2 * (q * (p ^ c * p ^ (m - c)) * w ^ 2) := by ac_rfl
        _ = 2 * (q * p ^ m * w ^ 2) := by rw [← hpm_split]
        _ = (q + 1) * (u * q) * (v * p ^ (m - c)) := hsig_N.symm
        _ = (q * p ^ (m - c)) * (u * v * (q + 1)) := by ac_rfl
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by omega) (Nat.pow_pos hp_pos)) hmul
  have hu_pos : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with rfl | h
    · have := sigmaPow_pos p m; rw [hsig_p] at this; simp at this
    · exact h
  have hv_pos : 1 ≤ v := by
    rcases Nat.eq_zero_or_pos v with rfl | h
    · have := sigma_pos hw2_pos; rw [hsig_w] at this; simp at this
    · exact h
  have h2pm : 2 * u * q < 3 * p ^ m := by
    have := two_mul_sigmaPow_lt (e := m) hp3; rw [hsig_p] at this; rw [Nat.mul_assoc]; exact this
  have hcore : u ^ 2 * v * q ^ 3 < 3 * p ^ c * N := by
    have h1 : 2 * (u ^ 2 * v * q ^ 3) < 2 * (3 * p ^ c * N) := by
      calc 2 * (u ^ 2 * v * q ^ 3)
          = q * (2 * u * q) * (u * v * q) := by
            have hq3' : q ^ 3 = q * q * q := by
              rw [show (3 : Nat) = 2 + 1 by decide, Nat.pow_succ, Nat.pow_two]
            rw [Nat.pow_two u, hq3']; ac_rfl
        _ < q * (3 * p ^ m) * (u * v * (q + 1)) :=
            Nat.mul_lt_mul_of_lt_of_lt
              (Nat.mul_lt_mul_of_pos_left h2pm (by omega))
              (Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos hu_pos hv_pos))
        _ = q * (3 * p ^ m) * (2 * w ^ 2 * p ^ c) := by rw [← h2w2]
        _ = 2 * (3 * p ^ c * (q * p ^ m * w ^ 2)) := by ac_rfl
        _ = 2 * (3 * p ^ c * N) := by rw [← hfac]
    exact Nat.lt_of_mul_lt_mul_left h1
  rcases Nat.eq_zero_or_pos c with rfl | hc_pos
  · simp only [Nat.pow_zero, Nat.mul_one] at hcore
    have hle : q ^ 3 ≤ u ^ 2 * v * q ^ 3 :=
      Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.pow_pos hu_pos) hv_pos)
    omega
  · -- When c ≥ 1: p^c ∣ (p - 1)*u - 1, so p^c < 2*u, hence u ≥ 3 (as u odd and p^c ≥ 3)!
    have hpc_ge3 : 3 ≤ p ^ c := by
      calc 3 ≤ p := hp3
        _ = p ^ 1 := (Nat.pow_one p).symm
        _ ≤ p ^ c := Nat.pow_le_pow_right hp_pos hc_pos
    have hpc_dvd : p ^ c ∣ (p - 1) * u - 1 := by
      have hsig1 := sigmaPow_mul_pred p m (by omega)
      rw [hsig_p] at hsig1
      have hpc_pm1 : p ^ c ∣ p ^ (m + 1) :=
        ⟨p ^ (m + 1 - c), by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]⟩
      rcases hdvd_q1 with ⟨k, hk⟩
      have h1 : (p - 1) * u * (q + 1) = p ^ (m + 1) + ((p - 1) * u - 1) := by
        have hpu : 1 ≤ (p - 1) * u := Nat.mul_pos (by omega) hu_pos
        have hexp : (p - 1) * u * (q + 1) = (p - 1) * (u * q) + (p - 1) * u := by
          rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
        omega
      have h2 : p ^ c ∣ (p - 1) * u * (q + 1) :=
        Nat.dvd_trans ⟨k, hk⟩ (Nat.dvd_mul_left _ _)
      rw [h1] at h2
      exact (Nat.dvd_add_right hpc_pm1).mp h2
    have hpc_lt_2u : p ^ c < 2 * u := by
      -- Since p^c ∣ (p-1)*u - 1 and p^c ∤ u (actually (p-1)*u - 1 ≥ 1 and if 2*u ≤ p^c then...)
      -- Wait: (p - 1)*u ≡ 1 (mod p^c), so u ≡ -((p^c - 1)/(p - 1)) ? Even simpler:
      -- Let B = ((p-1)*u - 1)/p^c. Wait: if p^c ≥ 2*u, could p^c ∣ (p-1)*u - 1?
      -- Check: (p-1)*u = B * p^c + 1. Since p^c ∣ p^c, B * p^c + 1 < p * u, so B < p * u / p^c.
      -- Wait: if 2*u ≤ p^c, then (p-1)*u - 1 < p*u ≤ p * p^c / 2! That only gives B < p/2!
      -- Ah! Use the EXACT congruence: B * p^c + 1 = (p-1)*u => B ≡ -1 (mod p)? No, mod (p-1):
      -- p^c ≡ 1 (mod p-1), so B + 1 ≡ 0 (mod p-1), hence p - 1 ∣ B + 1, so B ≥ p - 2!!
      rcases hpc_dvd with ⟨B, hB⟩
      have hB_pos : 1 ≤ B := by
        rcases Nat.eq_zero_or_pos B with rfl | h
        · simp at hB
          have hpu : 2 ≤ (p - 1) * u := by have := Nat.mul_le_mul (by omega : 2 ≤ p - 1) hu_pos; omega
          omega
        · exact h
      have hpc_mod : p ^ c % (p - 1) = 1 := by
        have hgen : ∀ k, p ^ k % (p - 1) = 1 := by
          intro k; induction k with
          | zero => simp; exact Nat.mod_eq_of_lt (by omega)
          | succ k ihk =>
            have hpm : p % (p - 1) = 1 := by
              calc p % (p - 1) = ((p - 1) * 1 + 1) % (p - 1) := congrArg (· % (p - 1)) (by omega)
                _ = ((p - 1) * 1 % (p - 1) + 1 % (p - 1)) % (p - 1) := Nat.add_mod _ _ _
                _ = 1 := by rw [Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
            rw [Nat.pow_succ, Nat.mul_mod, ihk, hpm, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
        exact hgen c
      have hdvd_B1 : p - 1 ∣ B + 1 := by
        have hpu1 : (p - 1) * u = p ^ c * B + 1 := by
          have : 1 ≤ (p - 1) * u := Nat.mul_pos (by omega) hu_pos; omega
        have hmod0 : (p ^ c * B + 1) % (p - 1) = 0 := by rw [← hpu1]; exact Nat.mul_mod_right (p - 1) u
        rw [Nat.add_mod, Nat.mul_mod, hpc_mod, Nat.one_mul, Nat.mod_mod, ← Nat.add_mod] at hmod0
        have : (B + 1) % (p - 1) = 0 := hmod0
        exact Nat.dvd_of_mod_eq_zero this
      have hB_ge : p - 2 ≤ B := by
        have := Nat.le_of_dvd (by omega) hdvd_B1; omega
      -- Now (p - 1) * u = p^c * B + 1 ≥ p^c * (p - 2) + 1!
      -- Since p ≥ 3: 2 * (p - 2) ≥ p - 1! (Check p = 3: 2*1 = 2 ≥ 2! For p ≥ 3: 2p - 4 ≥ p - 1!)
      have h1 : (p - 1) * p ^ c < (p - 1) * (2 * u) := by
        have hpu1 : (p - 1) * u = p ^ c * B + 1 := by
          have : 1 ≤ (p - 1) * u := Nat.mul_pos (by omega) hu_pos; omega
        have h2B : p - 1 ≤ 2 * B := by omega
        calc (p - 1) * p ^ c ≤ (2 * B) * p ^ c := Nat.mul_le_mul_right _ h2B
          _ < 2 * (p ^ c * B + 1) := by grind
          _ = 2 * ((p - 1) * u) := by rw [← hpu1]
          _ = (p - 1) * (2 * u) := by ac_rfl
      exact Nat.lt_of_mul_lt_mul_left h1
    have hu_ge3 : 3 ≤ u := by omega
    -- Now u * v * q^3 < 6 * N and u ≥ 3, v ≥ 1 => 3 * q^3 ≤ u * v * q^3 < 6 * N => q^3 < 2 * N < 3 * N!
    have hmul : u * (u * v * q ^ 3) < u * (6 * N) := by
      calc u * (u * v * q ^ 3) = u ^ 2 * v * q ^ 3 := by rw [Nat.pow_two]; ac_rfl
        _ < 3 * p ^ c * N := hcore
        _ < 3 * (2 * u) * N := by
            have : 3 * p ^ c < 3 * (2 * u) := Nat.mul_lt_mul_of_pos_left hpc_lt_2u (by decide)
            exact Nat.mul_lt_mul_of_pos_right this hperf.1
        _ = u * (6 * N) := by ac_rfl
    have huv : u * v * q ^ 3 < 6 * N := Nat.lt_of_mul_lt_mul_left hmul
    have h3q3 : 3 * q ^ 3 ≤ u * v * q ^ 3 := by
      have : 3 ≤ u * v := by
        calc 3 ≤ u := hu_ge3
          _ = u * 1 := (Nat.mul_one u).symm
          _ ≤ u * v := Nat.mul_le_mul_left u hv_pos
      exact Nat.mul_le_mul_right _ this
    omega

/-! =========================================================================
    SECTION 4: THEOREM 1 (SECOND-LARGEST PRIME FACTOR: Q^21 < 24576 * N^4)
    ========================================================================= -/

/-- Helper: from `Q^6 < 2 * N`, deduce `Q^21 < 24576 * N^4`. -/
theorem p2_of_pow6_lt_2N {N Q : Nat} (hN : 1 ≤ N) (h : Q ^ 6 < 2 * N) :
    Q ^ 21 < 24576 * N ^ 4 := by
  have h42 : (Q ^ 21) ^ 2 < (24576 * N ^ 4) ^ 2 := by
    have h7 := Nat.pow_lt_pow_left h (by decide : 7 ≠ 0)
    rw [← Nat.pow_mul, Nat.mul_pow] at h7
    have hN78 : N ^ 7 ≤ N ^ 8 := Nat.pow_le_pow_right hN (by decide)
    calc (Q ^ 21) ^ 2 = Q ^ 42 := by rw [← Nat.pow_mul]
      _ < 2 ^ 7 * N ^ 7 := h7
      _ ≤ 2 ^ 7 * N ^ 8 := Nat.mul_le_mul_left _ hN78
      _ < 24576 ^ 2 * N ^ 8 := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos hN)
      _ = (24576 * N ^ 4) ^ 2 := by rw [Nat.mul_pow, ← Nat.pow_mul]
  rcases Nat.lt_or_ge (Q ^ 21) (24576 * N ^ 4) with hlt | hge
  · exact hlt
  · exfalso; have := Nat.pow_le_pow_left hge 2; omega

/-- Helper: from `Q^11 < 96 * N^2`, deduce `Q^21 < 24576 * N^4`. -/
theorem p2_of_pow11_lt_96N2 {N Q : Nat} (hN : 1 ≤ N) (hQ : 1 ≤ Q) (h : Q ^ 11 < 96 * N ^ 2) :
    Q ^ 21 < 24576 * N ^ 4 := by
  have h2 := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
  rw [← Nat.pow_mul, Nat.mul_pow, ← Nat.pow_mul] at h2
  have hQle : Q ^ 21 ≤ Q ^ 22 := Nat.pow_le_pow_right hQ (by decide)
  have hcoeff : 96 ^ 2 * N ^ 4 < 24576 * N ^ 4 :=
    Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos hN)
  calc Q ^ 21 ≤ Q ^ 22 := hQle
    _ < 96 ^ 2 * N ^ 4 := h2
    _ < 24576 * N ^ 4 := hcoeff

/-- Helper: from `v * Q^5 < 2 * N` and `Q < 1536 * v^4`, deduce `Q^21 < 24576 * N^4`. -/
theorem p2_of_vQ5_and_Q_v4 {N Q v : Nat} (_hv : 1 ≤ v) (_hQ : 1 ≤ Q)
    (hvQ5 : v * Q ^ 5 < 2 * N) (hQv4 : Q < 1536 * v ^ 4) :
    Q ^ 21 < 24576 * N ^ 4 := by
  have h4 := Nat.pow_lt_pow_left hvQ5 (by decide : 4 ≠ 0)
  rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_pow] at h4
  have hmul : v ^ 4 * Q ^ 21 < v ^ 4 * (24576 * N ^ 4) := by
    calc v ^ 4 * Q ^ 21 = Q * (v ^ 4 * Q ^ 20) := by
          rw [Nat.pow_succ Q 20]; ac_rfl
      _ < (1536 * v ^ 4) * (2 ^ 4 * N ^ 4) := Nat.mul_lt_mul_of_lt_of_lt hQv4 h4
      _ = v ^ 4 * (24576 * N ^ 4) := by grind
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- Helper: from `v * Q^5 < 2 * N` and `Q < 24 * v^2`, deduce `Q^21 < 24576 * N^4`. -/
theorem p2_of_vQ5_and_Q_v2 {N Q v : Nat} (hN : 1 ≤ N) (_hv : 1 ≤ v) (hQ : 1 ≤ Q)
    (hvQ5 : v * Q ^ 5 < 2 * N) (hQv2 : Q < 24 * v ^ 2) :
    Q ^ 21 < 24576 * N ^ 4 := by
  have h2 := Nat.pow_lt_pow_left hvQ5 (by decide : 2 ≠ 0)
  rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_pow] at h2
  have hmul : v ^ 2 * Q ^ 11 < v ^ 2 * (96 * N ^ 2) := by
    calc v ^ 2 * Q ^ 11 = Q * (v ^ 2 * Q ^ 10) := by
          rw [Nat.pow_succ Q 10]; ac_rfl
      _ < (24 * v ^ 2) * (2 ^ 2 * N ^ 2) := Nat.mul_lt_mul_of_lt_of_lt hQv2 h2
      _ = v ^ 2 * (96 * N ^ 2) := by grind
  exact p2_of_pow11_lt_96N2 hN hQ (Nat.lt_of_mul_lt_mul_left hmul)

/-- Core reusable lemma for any configuration `N = B * M` where `B = P^{a_P} * Q^{a_Q}`
    (`Q < P` odd primes, `1 < B`), every prime factor of `M` is `< Q`, and `sigma M = v * P₁ * P₂`
    (with `P₁, P₂ ∈ {P, Q}`): proves `Q < 1536 * v^4`! -/
theorem two_factor_supply_gap {N B M Q P P₁ P₂ v : Nat}
    (hperf : IsOddPerfect N) (hM : 0 < M) (hB : 1 < B)
    (hQ3 : 3 ≤ Q) (_hQP : Q < P)
    (hP₁ : IsPrime P₁) (hP₂ : IsPrime P₂) (hP₁_ge : Q ≤ P₁) (hP₂_ge : Q ≤ P₂)
    (hfac : N = M * B) (hcop_MB : Nat.gcd M B = 1)
    (hB_rat : sigma B * (Q - 1) ^ 2 < B * Q ^ 2)
    (hM_lt : ∀ r, IsPrime r → r ∣ M → r < Q)
    (hsig_M : sigma M = v * (P₁ * P₂)) :
    Q < 1536 * v ^ 4 := by
  have hv_pos : 1 ≤ v := by
    rcases Nat.eq_zero_or_pos v with rfl | h
    · have := sigma_pos hM; rw [hsig_M] at this; simp at this
    · exact h
  have hdvd : P₁ * P₂ ∣ sigma M := ⟨v, by rw [hsig_M, Nat.mul_comm]⟩
  rcases component_extract_two hP₁ hP₂ hM hdvd with
    ⟨r₁, e₁, M₀, hr₁, he₁, hM₀, hMM₀, hcop_M₀r₁, _, hP12_r₁⟩ |
    ⟨r₁, e₁, r₂, e₂, M₀, hr₁, hr₂, hr12, he₁, he₂, hM₀, hMM₀,
      hcop_M₀r₁, hcop_M₀r₂, hcop_r12, _, _, hP_r1, hP_r2, hP12_r12⟩
  · -- t = 1: single component r₁^e₁ supplies P₁ * P₂
    have hr₁_dvd_M : r₁ ∣ M := by
      rw [hMM₀]
      exact Nat.dvd_trans ⟨r₁ ^ (e₁ - 1), by rw [Nat.mul_comm, ← Nat.pow_succ]; exact congrArg (r₁ ^ ·) (by omega)⟩
        (Nat.dvd_mul_left _ _)
    have hr₁_lt : r₁ < Q := hM_lt r₁ hr₁ hr₁_dvd_M
    have hr₁_odd : r₁ % 2 = 1 := by
      have hdN : r₁ ∣ N := Nat.dvd_trans hr₁_dvd_M ⟨B, hfac⟩
      rcases hdN with ⟨k, hk⟩
      by_cases h : r₁ % 2 = 1
      · exact h
      · exfalso; have h0 : r₁ % 2 = 0 := by omega
        have : N % 2 = 0 := by rw [hk, Nat.mul_mod, h0]; simp
        have := hperf.2.1; omega
    have hr₁3 : 3 ≤ r₁ := odd_prime_ge_three hr₁ hr₁_odd
    have hM₀_le_v : M₀ ≤ v := by
      have hsig_split : sigma M₀ * sigmaPow r₁ e₁ = v * (P₁ * P₂) := by
        rw [← hsig_M, hMM₀, sigma_mul_coprime hM₀ (Nat.pow_pos (by omega)) hcop_M₀r₁, sigma_prime_pow hr₁ e₁]
      rcases hP12_r₁ with ⟨k, hk⟩
      rw [hk] at hsig_split
      have hd_v : sigma M₀ ∣ v := by
        have h1 : (P₁ * P₂) * (sigma M₀ * k) = (P₁ * P₂) * v := by
          calc (P₁ * P₂) * (sigma M₀ * k) = sigma M₀ * (P₁ * P₂ * k) := by ac_rfl
            _ = v * (P₁ * P₂) := hsig_split
            _ = (P₁ * P₂) * v := by ac_rfl
        exact ⟨k, (Nat.mul_left_cancel (Nat.mul_pos (by omega) (by omega)) h1).symm⟩
      exact Nat.le_trans (sigma_ge_self hM₀) (Nat.le_of_dvd hv_pos hd_v)
    have hcop_M₀B : Nat.gcd M₀ B = 1 := (Nat.coprime_mul_iff_left.mp (hMM₀ ▸ hcop_MB)).1
    have hcop_r1B : Nat.gcd (r₁ ^ e₁) B = 1 := (Nat.coprime_mul_iff_left.mp (hMM₀ ▸ hcop_MB)).2
    have hstep := abundancy_gap_step1 hperf hM₀ hB (by decide : 2 ≤ 2) hr₁ hr₁3 he₁ hr₁_lt hP₁_ge
      (Nat.dvd_trans (Nat.dvd_mul_right P₁ P₂) hP12_r₁)
      (by rw [hfac, hMM₀]) hcop_M₀r₁ hcop_M₀B hcop_r1B hB_rat
    have hQ24 : Q < 24 * M₀ ^ 2 := by have := hstep.2.2; omega
    calc Q < 24 * M₀ ^ 2 := hQ24
      _ ≤ 24 * v ^ 2 := Nat.mul_le_mul_left 24 (Nat.pow_le_pow_left hM₀_le_v 2)
      _ ≤ 1536 * v ^ 4 := by
          have hv24 : v ^ 2 ≤ v ^ 4 := Nat.pow_le_pow_right hv_pos (by decide)
          exact Nat.mul_le_mul (by decide) hv24
  · -- t = 2: two distinct components r₁^e₁, r₂^e₂ with r₁ < r₂ < Q
    have hr₁_dvd_M : r₁ ∣ M := by
      rw [hMM₀]
      have h1 : r₁ ∣ r₁ ^ e₁ := ⟨r₁ ^ (e₁ - 1), by rw [Nat.mul_comm, ← Nat.pow_succ]; exact congrArg (r₁ ^ ·) (by omega)⟩
      exact Nat.dvd_trans h1 (Nat.dvd_trans (Nat.dvd_mul_left _ M₀) (Nat.dvd_mul_right _ _))
    have hr₂_dvd_M : r₂ ∣ M := by
      rw [hMM₀]
      have h1 : r₂ ∣ r₂ ^ e₂ := ⟨r₂ ^ (e₂ - 1), by rw [Nat.mul_comm, ← Nat.pow_succ]; exact congrArg (r₂ ^ ·) (by omega)⟩
      exact Nat.dvd_trans h1 (Nat.dvd_mul_left _ _)
    have hr₂_lt : r₂ < Q := hM_lt r₂ hr₂ hr₂_dvd_M
    have hr₁_odd : r₁ % 2 = 1 := by
      have hdN : r₁ ∣ N := Nat.dvd_trans hr₁_dvd_M ⟨B, hfac⟩
      rcases hdN with ⟨k, hk⟩
      by_cases h : r₁ % 2 = 1
      · exact h
      · exfalso; have h0 : r₁ % 2 = 0 := by omega
        have : N % 2 = 0 := by rw [hk, Nat.mul_mod, h0]; simp
        have := hperf.2.1; omega
    have hr₁3 : 3 ≤ r₁ := odd_prime_ge_three hr₁ hr₁_odd
    have hM₀_le_v : M₀ ≤ v := by
      have hsig_split : sigma M₀ * (sigmaPow r₁ e₁ * sigmaPow r₂ e₂) = v * (P₁ * P₂) := by
        have h1 : sigma M = sigma (M₀ * r₁ ^ e₁) * sigma (r₂ ^ e₂) := by
          rw [hMM₀]; exact sigma_mul_coprime (Nat.mul_pos hM₀ (Nat.pow_pos (by omega)))
            (Nat.pow_pos (by have := hr₂.1; omega)) (Nat.Coprime.mul_left hcop_M₀r₂ hcop_r12)
        have h2 : sigma (M₀ * r₁ ^ e₁) = sigma M₀ * sigma (r₁ ^ e₁) :=
          sigma_mul_coprime hM₀ (Nat.pow_pos (by omega)) hcop_M₀r₁
        rw [h2, sigma_prime_pow hr₁ e₁, sigma_prime_pow hr₂ e₂, Nat.mul_assoc] at h1
        rw [← h1, hsig_M]
      rcases hP12_r12 with ⟨k, hk⟩
      rw [hk] at hsig_split
      have hd_v : sigma M₀ ∣ v := by
        have h1 : (P₁ * P₂) * (sigma M₀ * k) = (P₁ * P₂) * v := by
          calc (P₁ * P₂) * (sigma M₀ * k) = sigma M₀ * (P₁ * P₂ * k) := by ac_rfl
            _ = v * (P₁ * P₂) := hsig_split
            _ = (P₁ * P₂) * v := by ac_rfl
        exact ⟨k, (Nat.mul_left_cancel (Nat.mul_pos (by omega) (by omega)) h1).symm⟩
      exact Nat.le_trans (sigma_ge_self hM₀) (Nat.le_of_dvd hv_pos hd_v)
    have hcop_M01_B : Nat.gcd (M₀ * r₁ ^ e₁) B = 1 := (Nat.coprime_mul_iff_left.mp (hMM₀ ▸ hcop_MB)).1
    have hcop_M₀B : Nat.gcd M₀ B = 1 := (Nat.coprime_mul_iff_left.mp hcop_M01_B).1
    have hcop_r1B : Nat.gcd (r₁ ^ e₁) B = 1 := (Nat.coprime_mul_iff_left.mp hcop_M01_B).2
    have hcop_r2B : Nat.gcd (r₂ ^ e₂) B = 1 := (Nat.coprime_mul_iff_left.mp (hMM₀ ▸ hcop_MB)).2
    have hQ1536 : Q < 1536 * M₀ ^ 4 := by
      rcases hP_r1 with h1 | h1 <;> rcases hP_r2 with h2 | h2
      · exact abundancy_gap_step2 hperf hM₀ hB hr₁ hr₁3 hr₂ hr12 he₁ he₂ hr₂_lt hP₁_ge hP₁_ge h1 h2
          (by rw [hfac, hMM₀]) hcop_M₀r₁ hcop_M₀r₂ hcop_M₀B hcop_r12 hcop_r1B hcop_r2B hB_rat
      · exact abundancy_gap_step2 hperf hM₀ hB hr₁ hr₁3 hr₂ hr12 he₁ he₂ hr₂_lt hP₁_ge hP₂_ge h1 h2
          (by rw [hfac, hMM₀]) hcop_M₀r₁ hcop_M₀r₂ hcop_M₀B hcop_r12 hcop_r1B hcop_r2B hB_rat
      · exact abundancy_gap_step2 hperf hM₀ hB hr₁ hr₁3 hr₂ hr12 he₁ he₂ hr₂_lt hP₂_ge hP₁_ge h1 h2
          (by rw [hfac, hMM₀]) hcop_M₀r₁ hcop_M₀r₂ hcop_M₀B hcop_r12 hcop_r1B hcop_r2B hB_rat
      · exact abundancy_gap_step2 hperf hM₀ hB hr₁ hr₁3 hr₂ hr12 he₁ he₂ hr₂_lt hP₂_ge hP₂_ge h1 h2
          (by rw [hfac, hMM₀]) hcop_M₀r₁ hcop_M₀r₂ hcop_M₀B hcop_r12 hcop_r1B hcop_r2B hB_rat
    exact Nat.lt_of_lt_of_le hQ1536 (Nat.mul_le_mul_left 1536 (Nat.pow_le_pow_left hM₀_le_v 4))

/-- Core reusable 1-factor supply gap: if `N = M * B`, `sigma M = c * v * P_*` (`c ∈ {1, 2}`),
    `P_* ≥ Q` prime, `sigma B * (Q - 1)^2 < B * Q^2`, every prime dividing `M` is `< Q`,
    then `Q < 24 * (c * v)^2`. -/
theorem one_factor_supply_gap {N B M Q P_star c v : Nat}
    (hperf : IsOddPerfect N) (hM : 0 < M) (hB : 1 < B)
    (hQ3 : 3 ≤ Q) (hP : IsPrime P_star) (hP_ge : Q ≤ P_star) (_hc : 1 ≤ c)
    (hfac : N = M * B) (hcop_MB : Nat.gcd M B = 1)
    (hB_rat : sigma B * (Q - 1) ^ 2 < B * Q ^ 2)
    (hM_lt : ∀ r, IsPrime r → r ∣ M → r < Q)
    (hsig_M : sigma M = c * v * P_star) :
    Q < 24 * (c * v) ^ 2 := by
  have hcv_pos : 1 ≤ c * v := by
    rcases Nat.eq_zero_or_pos (c * v) with h0 | h
    · have := sigma_pos hM; rw [hsig_M, h0, Nat.zero_mul] at this; omega
    · exact h
  have hdvd : P_star ∣ sigma M := ⟨c * v, by rw [hsig_M, Nat.mul_comm]⟩
  rcases component_extract_prime hP hM hdvd with ⟨r₁, e₁, M₀, hr₁, he₁, hM₀, hMM₀, hcop_M₀r₁, _, hP_r₁⟩
  have hr₁_dvd_M : r₁ ∣ M := by
    rw [hMM₀]
    exact Nat.dvd_trans ⟨r₁ ^ (e₁ - 1), by rw [Nat.mul_comm, ← Nat.pow_succ]; exact congrArg (r₁ ^ ·) (by omega)⟩
      (Nat.dvd_mul_left _ _)
  have hr₁_lt : r₁ < Q := hM_lt r₁ hr₁ hr₁_dvd_M
  have hr₁_odd : r₁ % 2 = 1 := by
    have hdN : r₁ ∣ N := Nat.dvd_trans hr₁_dvd_M ⟨B, hfac⟩
    rcases hdN with ⟨k, hk⟩
    by_cases h : r₁ % 2 = 1
    · exact h
    · exfalso; have h0 : r₁ % 2 = 0 := by omega
      have : N % 2 = 0 := by rw [hk, Nat.mul_mod, h0]; simp
      have := hperf.2.1; omega
  have hr₁3 : 3 ≤ r₁ := odd_prime_ge_three hr₁ hr₁_odd
  have hM₀_le : M₀ ≤ c * v := by
    have hsig_split : sigma M₀ * sigmaPow r₁ e₁ = (c * v) * P_star := by
      rw [← hsig_M, hMM₀, sigma_mul_coprime hM₀ (Nat.pow_pos (by omega)) hcop_M₀r₁, sigma_prime_pow hr₁ e₁]
    rcases hP_r₁ with ⟨k, hk⟩
    rw [hk] at hsig_split
    have hd_cv : sigma M₀ ∣ c * v := by
      have h1 : P_star * (sigma M₀ * k) = P_star * (c * v) := by
        calc P_star * (sigma M₀ * k) = sigma M₀ * (P_star * k) := by ac_rfl
          _ = (c * v) * P_star := hsig_split
          _ = P_star * (c * v) := by ac_rfl
      exact ⟨k, (Nat.mul_left_cancel (by omega : 0 < P_star) h1).symm⟩
    exact Nat.le_trans (sigma_ge_self hM₀) (Nat.le_of_dvd hcv_pos hd_cv)
  have hcop_M₀B : Nat.gcd M₀ B = 1 := (Nat.coprime_mul_iff_left.mp (hMM₀ ▸ hcop_MB)).1
  have hcop_r1B : Nat.gcd (r₁ ^ e₁) B = 1 := (Nat.coprime_mul_iff_left.mp (hMM₀ ▸ hcop_MB)).2
  have hstep := abundancy_gap_step1 hperf hM₀ hB (by decide : 2 ≤ 2) hr₁ hr₁3 he₁ hr₁_lt hP_ge hP_r₁
    (by rw [hfac, hMM₀]) hcop_M₀r₁ hcop_M₀B hcop_r1B hB_rat
  have hQ24 : Q < 24 * M₀ ^ 2 := by have := hstep.2.2; omega
  exact Nat.lt_of_lt_of_le hQ24 (Nat.mul_le_mul_left 24 (Nat.pow_le_pow_left hM₀_le 2))

/-- Helper: ratio bound for `B = Q^{a_Q} * P^{a_P}` with `Q < P` odd primes. -/
theorem top_two_block_ratio {Q P aQ aP : Nat}
    (hQ : IsPrime Q) (hP : IsPrime P) (hQ3 : 3 ≤ Q) (hQP : Q < P) :
    sigma (Q ^ aQ * P ^ aP) * (Q - 1) ^ 2 < (Q ^ aQ * P ^ aP) * Q ^ 2 := by
  have hcop : Nat.gcd (Q ^ aQ) (P ^ aP) = 1 :=
    Nat.Coprime.pow_left aQ (Nat.Coprime.pow_right aP (prime_coprime_of_ne hQ hP (by omega)))
  have h1 : sigma (Q ^ aQ) * (Q - 1) ^ 1 < Q ^ aQ * Q ^ 1 := by
    simpa using sigma_prime_pow_ratio_lt hQ (by omega : 2 ≤ Q) (Nat.le_refl Q)
  have h2 : sigma (P ^ aP) * (Q - 1) ^ 1 < P ^ aP * Q ^ 1 := by
    simpa using sigma_prime_pow_ratio_lt hP (by omega : 2 ≤ Q) (by omega : Q ≤ P)
  have := block_ratio_mul (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)) hcop h1 h2
  simpa using this

/-- Helper: extract exact exponent `c = v_Q(P + 1) ≤ 2` and quotient `m` when `Q^2 ∥ N`. -/
theorem split_Q_val_P_succ {Q P : Nat} (hQ : IsPrime Q) (hQ3 : 3 ≤ Q) (hP_odd : P % 2 = 1) :
    (¬ Q ∣ P + 1) ∨
    (∃ m, 1 ≤ m ∧ P + 1 = 2 * m * Q ∧ ¬ Q ∣ m) ∨
    (∃ m, 1 ≤ m ∧ P + 1 = 2 * m * Q ^ 2) := by
  by_cases h1 : Q ∣ P + 1
  · rcases h1 with ⟨k, hk⟩
    have hk_even : 2 ∣ k := by
      have h2 : (P + 1) % 2 = 0 := by omega
      rw [hk, Nat.mul_mod] at h2
      have hQ_odd : Q % 2 = 1 := by
        by_cases h : Q % 2 = 1; (· exact h)
        exfalso
        have h2d : 2 ∣ Q := Nat.dvd_of_mod_eq_zero (by omega)
        rcases hQ.2 2 h2d with h1 | h2e <;> omega
      rw [hQ_odd, Nat.one_mul, Nat.mod_mod] at h2
      exact Nat.dvd_of_mod_eq_zero h2
    rcases hk_even with ⟨m, rfl⟩
    have hm_pos : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | h; (· omega); exact h
    by_cases h2 : Q ∣ m
    · rcases h2 with ⟨m', rfl⟩
      have hm'_pos : 1 ≤ m' := by
        rcases Nat.eq_zero_or_pos m' with rfl | h; (· simp at hm_pos); exact h
      right; right
      exact ⟨m', hm'_pos, by rw [hk, Nat.pow_two]; ac_rfl⟩
    · right; left
      exact ⟨m, hm_pos, by rw [hk]; ac_rfl, h2⟩
  · left; exact h1

/-- Helper: Case 1 (Q = q ∥ N, P^2 ∥ N, N = Q * P^2 * M) gives BOTH
    `Q^21 < 24576 * N^4` AND `(P * Q)^25 < 5^25 * N^12`. -/
theorem case1_bounds {N Q P M : Nat}
    (hperf : IsOddPerfect N)
    (hQ : IsPrime Q) (hQ3 : 3 ≤ Q) (hP : IsPrime P) (hQP : Q < P) (hM : 0 < M)
    (hfac : N = M * (Q * P ^ 2))
    (hcop_MQ : Nat.gcd M Q = 1) (hcop_MP : Nat.gcd M (P ^ 2) = 1)
    (hM_lt : ∀ r, IsPrime r → r ∣ M → r < Q) :
    Q ^ 21 < 24576 * N ^ 4 ∧ (P * Q) ^ 25 < 5 ^ 25 * N ^ 12 := by
  have hQ_odd : Q % 2 = 1 := by
    have hd : Q ∣ N := ⟨M * P ^ 2, by rw [hfac]; ac_rfl⟩
    rcases hd with ⟨k, hk⟩; by_cases h : Q % 2 = 1; (· exact h)
    exfalso; have h0 : Q % 2 = 0 := by omega
    have : N % 2 = 0 := by rw [hk, Nat.mul_mod, h0, Nat.zero_mul]
    have := hperf.2.1; omega
  have hP_odd : P % 2 = 1 := by
    have hd : P ∣ N := ⟨M * Q * P, by rw [hfac, Nat.pow_two]; ac_rfl⟩
    rcases hd with ⟨k, hk⟩; by_cases h : P % 2 = 1; (· exact h)
    exfalso; have h0 : P % 2 = 0 := by omega
    have : N % 2 = 0 := by rw [hk, Nat.mul_mod, h0, Nat.zero_mul]
    have := hperf.2.1; omega
  have hP3 : 3 ≤ P := odd_prime_ge_three hP hP_odd
  have hcop_QP : Nat.gcd Q (P ^ 2) = 1 := Nat.Coprime.pow_right 2 (prime_coprime_of_ne hQ hP (by omega))
  have hcop_MB : Nat.gcd M (Q * P ^ 2) = 1 := Nat.Coprime.mul_right hcop_MQ hcop_MP
  have hB_gt1 : 1 < Q * P ^ 2 := by
    have : 3 * 9 ≤ Q * P ^ 2 := Nat.mul_le_mul hQ3 (by rw [Nat.pow_two]; exact Nat.mul_le_mul hP3 hP3); omega
  have hB_rat : sigma (Q * P ^ 2) * (Q - 1) ^ 2 < (Q * P ^ 2) * Q ^ 2 := by
    have := top_two_block_ratio (aQ := 1) (aP := 2) hQ hP hQ3 hQP
    simpa using this
  have hsig_N : sigma M * (Q + 1) * sigmaPow P 2 = 2 * (M * (Q * P ^ 2)) := by
    have h1 := sigma_mul_coprime hM (by omega : 0 < Q * P ^ 2) hcop_MB
    have h2 := sigma_mul_coprime (by omega : 0 < Q) (Nat.pow_pos (by omega : 0 < P)) hcop_QP
    rw [sigma_prime hQ, sigma_prime_pow hP 2] at h2
    rw [h2, ← Nat.mul_assoc (sigma M)] at h1
    rw [← h1, ← hfac]; exact hperf.2.2
  -- P ∤ (Q + 1) because P ≥ Q + 2 > Q + 1!
  have hP_nd_Q1 : ¬ P ∣ Q + 1 := fun h => by
    have := Nat.le_of_dvd (by omega) h; omega
  have hP2_dvd_sigM : P ^ 2 ∣ sigma M := by
    have h1 : P ^ 2 ∣ sigma M * ((Q + 1) * sigmaPow P 2) :=
      ⟨2 * M * Q, by
        calc sigma M * ((Q + 1) * sigmaPow P 2)
            = sigma M * (Q + 1) * sigmaPow P 2 := by ac_rfl
          _ = 2 * (M * (Q * P ^ 2)) := hsig_N
          _ = P ^ 2 * (2 * M * Q) := by ac_rfl⟩
    have hcop_P2 : Nat.gcd (P ^ 2) ((Q + 1) * sigmaPow P 2) = 1 :=
      Nat.Coprime.mul_right
        (Nat.Coprime.pow_left 2 (prime_coprime_of_not_dvd hP hP_nd_Q1))
        (coprime_prime_pow_sigmaPow hP 2)
    exact Nat.Coprime.dvd_of_dvd_mul_right hcop_P2 h1
  rcases hP2_dvd_sigM with ⟨v, hv⟩
  have hv_pos : 1 ≤ v := by
    rcases Nat.eq_zero_or_pos v with rfl | h
    · have := sigma_pos hM; rw [hv] at this; simp at this
    · exact h
  -- Note: P^4 < P^2 * sigmaPow P 2 ≤ 2 * N (since P^2 * sigmaPow P 2 ∣ 2 * N)!
  have hP4_2N : P ^ 4 < 2 * N := by
    have hdiv : P ^ 2 * sigmaPow P 2 ∣ 2 * N := by
      have hcop := coprime_prime_pow_sigmaPow hP 2
      have hd1 : P ^ 2 ∣ 2 * N := ⟨2 * M * Q, by rw [hfac]; ac_rfl⟩
      have hd2 : sigmaPow P 2 ∣ 2 * N := ⟨sigma M * (Q + 1), by rw [hfac, ← hsig_N]; ac_rfl⟩
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hd1 hd2
    have hle := Nat.le_of_dvd (by have := hperf.1; omega) hdiv
    have hgt : P ^ 4 < P ^ 2 * sigmaPow P 2 := by
      rw [show 4 = 2 + 2 by decide, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_left (sigmaPow_gt_pow (by decide)) (Nat.pow_pos (by omega))
    omega
  by_cases hQ_dvd : Q ∣ sigmaPow P 2
  · -- Subcase 1b: Q ∣ P^2 + P + 1!
    rcases hQ_dvd with ⟨u, hu⟩
    have hu_pos : 1 ≤ u := by
      rcases Nat.eq_zero_or_pos u with rfl | h
      · have := sigmaPow_pos P 2; rw [hu] at this; simp at this
      · exact h
    have h2M : 2 * M = u * v * (Q + 1) := by
      have hmul : (Q * P ^ 2) * (2 * M) = (Q * P ^ 2) * (u * v * (Q + 1)) := by
        calc (Q * P ^ 2) * (2 * M) = 2 * (M * (Q * P ^ 2)) := by ac_rfl
          _ = sigma M * (Q + 1) * sigmaPow P 2 := hsig_N.symm
          _ = (P ^ 2 * v) * (Q + 1) * (Q * u) := by rw [hv, hu]
          _ = (Q * P ^ 2) * (u * v * (Q + 1)) := by ac_rfl
      exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
    have hP4Qv : P ^ 4 * Q * v < 2 * N := by
      have h2N : 2 * N = P ^ 2 * sigmaPow P 2 * v * (Q + 1) := by
        calc 2 * N = (Q * P ^ 2) * (2 * M) := by rw [hfac]; ac_rfl
          _ = (Q * P ^ 2) * (u * v * (Q + 1)) := by rw [h2M]
          _ = P ^ 2 * (Q * u) * v * (Q + 1) := by ac_rfl
          _ = P ^ 2 * sigmaPow P 2 * v * (Q + 1) := by rw [← hu]
      rw [h2N]
      have h1 : P ^ 4 < P ^ 2 * sigmaPow P 2 := by
        rw [show 4 = 2 + 2 by decide, Nat.pow_add]
        exact Nat.mul_lt_mul_of_pos_left (sigmaPow_gt_pow (by decide)) (Nat.pow_pos (by omega))
      calc P ^ 4 * Q * v = P ^ 4 * (v * Q) := by ac_rfl
        _ < (P ^ 2 * sigmaPow P 2) * (v * (Q + 1)) :=
            Nat.mul_lt_mul_of_lt_of_lt h1 (Nat.mul_lt_mul_of_pos_left (by omega) hv_pos)
        _ = P ^ 2 * sigmaPow P 2 * v * (Q + 1) := by ac_rfl
    have hvQ5 : v * Q ^ 5 < 2 * N := by
      have hQ5 : Q ^ 5 ≤ P ^ 4 * Q := by
        rw [show 5 = 4 + 1 by decide, Nat.pow_succ]
        exact Nat.mul_le_mul_right Q (Nat.pow_le_pow_left (by omega) 4)
      calc v * Q ^ 5 ≤ v * (P ^ 4 * Q) := Nat.mul_le_mul_left v hQ5
        _ = P ^ 4 * Q * v := by ac_rfl
        _ < 2 * N := hP4Qv
    have hQv4 : Q < 1536 * v ^ 4 :=
      two_factor_supply_gap hperf hM hB_gt1 hQ3 hQP hP hP (by omega) (by omega)
        hfac hcop_MB hB_rat hM_lt (by rw [hv, Nat.pow_two]; ac_rfl)
    refine ⟨p2_of_vQ5_and_Q_v4 hv_pos (by omega) hvQ5 hQv4, ?_⟩
    -- Top-two product: (P*Q)^21 < (2N)^8 * 1536^2 => (P*Q)^25 < 5^25 * N^12
    have hPQ21 : (P * Q) ^ 21 < 256 * 1536 ^ 2 * N ^ 8 := by
      have h8 := Nat.pow_lt_pow_left hP4Qv (by decide : 8 ≠ 0)
      have h2 := Nat.pow_lt_pow_left hQv4 (by decide : 2 ≠ 0)
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_pow] at h8
      rw [Nat.mul_pow, ← Nat.pow_mul] at h2
      have hQP11 : Q ^ 11 ≤ P ^ 11 := Nat.pow_le_pow_left (by omega) 11
      have hmul : (P ^ 11 * v ^ 8) * (P * Q) ^ 21 < (P ^ 11 * v ^ 8) * (256 * 1536 ^ 2 * N ^ 8) := by
        calc (P ^ 11 * v ^ 8) * (P * Q) ^ 21
            = (P ^ 32 * Q ^ 8 * v ^ 8) * Q ^ 2 * Q ^ 11 := by
              rw [Nat.mul_pow]
              have hP32 : P ^ 11 * P ^ 21 = P ^ 32 := by rw [← Nat.pow_add]
              have hQ21 : Q ^ 21 = Q ^ 8 * Q ^ 2 * Q ^ 11 := by rw [← Nat.pow_add, ← Nat.pow_add]
              rw [hQ21]; calc P ^ 11 * v ^ 8 * (P ^ 21 * (Q ^ 8 * Q ^ 2 * Q ^ 11))
                = (P ^ 11 * P ^ 21) * Q ^ 8 * v ^ 8 * Q ^ 2 * Q ^ 11 := by ac_rfl
                _ = P ^ 32 * Q ^ 8 * v ^ 8 * Q ^ 2 * Q ^ 11 := by rw [hP32]
          _ ≤ (P ^ 32 * Q ^ 8 * v ^ 8) * Q ^ 2 * P ^ 11 := Nat.mul_le_mul_left _ hQP11
          _ < ((2 ^ 8 * N ^ 8) * (1536 ^ 2 * v ^ 8)) * P ^ 11 :=
              Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_lt_of_lt h8 h2) (Nat.pow_pos (by omega))
          _ = (P ^ 11 * v ^ 8) * (256 * 1536 ^ 2 * N ^ 8) := by
              have : 2 ^ 8 = 256 := by decide
              rw [this]; ac_rfl
      exact Nat.lt_of_mul_lt_mul_left hmul
    -- Compare (P*Q)^21 < 256*1536^2 * N^8 with (P*Q)^25 < 5^25 * N^12:
    have hpow21 : ((P * Q) ^ 25) ^ 21 < (5 ^ 25 * N ^ 12) ^ 21 := by
      have h25 := Nat.pow_lt_pow_left hPQ21 (by decide : 25 ≠ 0)
      rw [Nat.mul_pow (256 * 1536 ^ 2), ← Nat.pow_mul N] at h25
      have hNpow : N ^ (8 * 25) ≤ N ^ (12 * 21) := Nat.pow_le_pow_right hperf.1 (by decide)
      have hpow_comm : ∀ (a m n : Nat), (a ^ m) ^ n = (a ^ n) ^ m := fun a m n => by
        rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
      have hcoeff : (256 * 1536 ^ 2) ^ 25 ≤ (5 ^ 25) ^ 21 := by
        have hbase : 256 * 1536 ^ 2 ≤ 5 ^ 21 := by decide
        calc (256 * 1536 ^ 2) ^ 25 ≤ (5 ^ 21) ^ 25 := Nat.pow_le_pow_left hbase 25
          _ = (5 ^ 25) ^ 21 := hpow_comm 5 21 25
      calc ((P * Q) ^ 25) ^ 21 = ((P * Q) ^ 21) ^ 25 := hpow_comm (P * Q) 25 21
        _ < (256 * 1536 ^ 2) ^ 25 * N ^ (8 * 25) := h25
        _ ≤ (5 ^ 25) ^ 21 * N ^ (12 * 21) := Nat.mul_le_mul hcoeff hNpow
        _ = (5 ^ 25 * N ^ 12) ^ 21 := by rw [Nat.mul_pow, ← Nat.pow_mul N 12 21]
    rcases Nat.lt_or_ge ((P * Q) ^ 25) (5 ^ 25 * N ^ 12) with hlt | hge
    · exact hlt
    · exfalso; have := Nat.pow_le_pow_left hge 21; omega
  · -- Subcase 1a: Q ∤ P^2 + P + 1 => Q ∣ v => Q^6 < 2*N!
    have hQ_dvd_v : Q ∣ v := by
      have h1 : Q ∣ v * ((Q + 1) * sigmaPow P 2) := by
        have h2 : P ^ 2 * (Q * (2 * M)) = P ^ 2 * (v * ((Q + 1) * sigmaPow P 2)) := by
          calc P ^ 2 * (Q * (2 * M)) = 2 * (M * (Q * P ^ 2)) := by ac_rfl
            _ = sigma M * (Q + 1) * sigmaPow P 2 := hsig_N.symm
            _ = (P ^ 2 * v) * (Q + 1) * sigmaPow P 2 := by rw [hv]
            _ = P ^ 2 * (v * ((Q + 1) * sigmaPow P 2)) := by ac_rfl
        exact ⟨2 * M, (Nat.mul_left_cancel (Nat.pow_pos (by omega : 0 < P)) h2).symm⟩
      have hQ_nd_Q1 : ¬ Q ∣ Q + 1 := fun h => by
        have := (Nat.dvd_add_right (Nat.dvd_refl Q)).mp h
        have := Nat.le_of_dvd (by decide : 0 < 1) this; omega
      have hcop_Q : Nat.gcd Q ((Q + 1) * sigmaPow P 2) = 1 :=
        Nat.Coprime.mul_right (prime_coprime_of_not_dvd hQ hQ_nd_Q1) (prime_coprime_of_not_dvd hQ hQ_dvd)
      exact Nat.Coprime.dvd_of_dvd_mul_right hcop_Q h1
    rcases hQ_dvd_v with ⟨v₁, hv₁⟩
    have hv₁_pos : 1 ≤ v₁ := by
      rcases Nat.eq_zero_or_pos v₁ with rfl | h; (· simp at hv₁; omega); exact h
    have h2M : 2 * M = (Q + 1) * sigmaPow P 2 * v₁ := by
      have hmul : (Q * P ^ 2) * (2 * M) = (Q * P ^ 2) * ((Q + 1) * sigmaPow P 2 * v₁) := by
        calc (Q * P ^ 2) * (2 * M) = 2 * (M * (Q * P ^ 2)) := by ac_rfl
          _ = (P ^ 2 * (Q * v₁)) * (Q + 1) * sigmaPow P 2 := by rw [← hsig_N, hv, hv₁]
          _ = (Q * P ^ 2) * ((Q + 1) * sigmaPow P 2 * v₁) := by ac_rfl
      exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
    have hQ6 : Q ^ 6 < 2 * N := by
      have h2N : 2 * N = Q * (Q + 1) * P ^ 2 * sigmaPow P 2 * v₁ := by
        calc 2 * N = (Q * P ^ 2) * (2 * M) := by rw [hfac]; ac_rfl
          _ = (Q * P ^ 2) * ((Q + 1) * sigmaPow P 2 * v₁) := by rw [h2M]
          _ = Q * (Q + 1) * P ^ 2 * sigmaPow P 2 * v₁ := by ac_rfl
      rw [h2N]
      have h1 : Q ^ 2 < Q * (Q + 1) := by rw [Nat.pow_two]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      have h2 : Q ^ 4 < P ^ 2 * sigmaPow P 2 := by
        calc Q ^ 4 ≤ P ^ 4 := Nat.pow_le_pow_left (by omega) 4
          _ = P ^ 2 * P ^ 2 := by rw [← Nat.pow_add]
          _ < P ^ 2 * sigmaPow P 2 := Nat.mul_lt_mul_of_pos_left (sigmaPow_gt_pow (by decide)) (Nat.pow_pos (by omega))
      calc Q ^ 6 = Q ^ 2 * Q ^ 4 * 1 := by rw [← Nat.pow_add, Nat.mul_one]
        _ < (Q * (Q + 1)) * (P ^ 2 * sigmaPow P 2) * v₁ :=
            Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt h1 h2) hv₁_pos (by omega)
        _ = Q * (Q + 1) * P ^ 2 * sigmaPow P 2 * v₁ := by ac_rfl
    refine ⟨p2_of_pow6_lt_2N hperf.1 hQ6, ?_⟩
    -- (P*Q)^12 = (P^4)^3 * (Q^6)^2 < (2N)^3 * (2N)^2 = 32 * N^5 => (P*Q)^25 < 5^25 * N^12
    have hPQ12 : (P * Q) ^ 12 < 32 * N ^ 5 := by
      have h3 := Nat.pow_lt_pow_left hP4_2N (by decide : 3 ≠ 0)
      have h2 := Nat.pow_lt_pow_left hQ6 (by decide : 2 ≠ 0)
      rw [← Nat.pow_mul, Nat.mul_pow] at h3 h2
      calc (P * Q) ^ 12 = P ^ 12 * Q ^ 12 := Nat.mul_pow P Q 12
        _ < (2 ^ 3 * N ^ 3) * (2 ^ 2 * N ^ 2) := Nat.mul_lt_mul_of_lt_of_lt h3 h2
        _ = 32 * N ^ 5 := by rw [show (5 : Nat) = 3 + 2 by decide, Nat.pow_add]; grind
    have hpow12 : ((P * Q) ^ 25) ^ 12 < (5 ^ 25 * N ^ 12) ^ 12 := by
      have h25 := Nat.pow_lt_pow_left hPQ12 (by decide : 25 ≠ 0)
      rw [Nat.mul_pow 32] at h25
      have hpow_le : ∀ (a b c d : Nat), a * b ≤ c * d → (N ^ a) ^ b ≤ (N ^ c) ^ d := by
        intro a b c d hab; rw [← Nat.pow_mul, ← Nat.pow_mul]; exact Nat.pow_le_pow_right hperf.1 hab
      have hNpow : (N ^ 5) ^ 25 ≤ (N ^ 12) ^ 12 := hpow_le 5 25 12 12 (by decide)
      have hpow_comm : ∀ (a m n : Nat), (a ^ m) ^ n = (a ^ n) ^ m := fun a m n => by
        rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
      have hcoeff : 32 ^ 25 ≤ (5 ^ 25) ^ 12 := by
        have hbase : 32 ≤ 5 ^ 12 := by decide
        calc 32 ^ 25 ≤ (5 ^ 12) ^ 25 := Nat.pow_le_pow_left hbase 25
          _ = (5 ^ 25) ^ 12 := hpow_comm 5 12 25
      calc ((P * Q) ^ 25) ^ 12 = ((P * Q) ^ 12) ^ 25 := hpow_comm (P * Q) 25 12
        _ < 32 ^ 25 * (N ^ 5) ^ 25 := h25
        _ ≤ (5 ^ 25) ^ 12 * (N ^ 12) ^ 12 := Nat.mul_le_mul hcoeff hNpow
        _ = (5 ^ 25 * N ^ 12) ^ 12 := by rw [Nat.mul_pow]
    rcases Nat.lt_or_ge ((P * Q) ^ 25) (5 ^ 25 * N ^ 12) with hlt | hge
    · exact hlt
    · exfalso; have := Nat.pow_le_pow_left hge 12; omega

/-- Helper: Case 2 (P = q ∥ N, Q^2 ∥ N, N = M * (P * Q^2)) gives BOTH
    `Q^21 < 24576 * N^4` AND `(P * Q)^25 < 5^25 * N^12` (using `P^3 < 3 * N`). -/
theorem case2_bounds {N Q P M : Nat}
    (hperf : IsOddPerfect N)
    (hQ : IsPrime Q) (hQ3 : 3 ≤ Q) (hP : IsPrime P) (hQP : Q < P) (hM : 0 < M)
    (hfac : N = M * (P * Q ^ 2))
    (hcop_MP : Nat.gcd M P = 1) (hcop_MQ : Nat.gcd M (Q ^ 2) = 1)
    (hM_lt : ∀ r, IsPrime r → r ∣ M → r < Q)
    (hP3_3N : P ^ 3 < 3 * N) :
    Q ^ 21 < 24576 * N ^ 4 ∧ (P * Q) ^ 25 < 5 ^ 25 * N ^ 12 := by
  have hQ_odd : Q % 2 = 1 := by
    have hd : Q ∣ N := ⟨M * P * Q, by rw [hfac, Nat.pow_two]; ac_rfl⟩
    rcases hd with ⟨k, hk⟩; by_cases h : Q % 2 = 1; (· exact h)
    exfalso; have h0 : Q % 2 = 0 := by omega
    have : N % 2 = 0 := by rw [hk, Nat.mul_mod, h0, Nat.zero_mul]
    have := hperf.2.1; omega
  have hP_odd : P % 2 = 1 := by
    have hd : P ∣ N := ⟨M * Q ^ 2, by rw [hfac]; ac_rfl⟩
    rcases hd with ⟨k, hk⟩; by_cases h : P % 2 = 1; (· exact h)
    exfalso; have h0 : P % 2 = 0 := by omega
    have : N % 2 = 0 := by rw [hk, Nat.mul_mod, h0, Nat.zero_mul]
    have := hperf.2.1; omega
  have hP3 : 3 ≤ P := odd_prime_ge_three hP hP_odd
  have hcop_PQ : Nat.gcd P (Q ^ 2) = 1 := Nat.Coprime.pow_right 2 (prime_coprime_of_ne hP hQ (by omega))
  have hcop_MB : Nat.gcd M (P * Q ^ 2) = 1 := Nat.Coprime.mul_right hcop_MP hcop_MQ
  have hB_gt1 : 1 < P * Q ^ 2 := by
    have : 3 * 9 ≤ P * Q ^ 2 := Nat.mul_le_mul hP3 (by rw [Nat.pow_two]; exact Nat.mul_le_mul hQ3 hQ3); omega
  have hB_rat : sigma (P * Q ^ 2) * (Q - 1) ^ 2 < (P * Q ^ 2) * Q ^ 2 := by
    have := top_two_block_ratio (aQ := 2) (aP := 1) hQ hP hQ3 hQP
    rw [Nat.pow_one, Nat.mul_comm (Q ^ 2) P] at this; exact this
  have hsig_N : sigma M * (P + 1) * sigmaPow Q 2 = 2 * (M * (P * Q ^ 2)) := by
    have h1 := sigma_mul_coprime hM (by omega : 0 < P * Q ^ 2) hcop_MB
    have h2 := sigma_mul_coprime (by omega : 0 < P) (Nat.pow_pos (by omega : 0 < Q)) hcop_PQ
    rw [sigma_prime hP, sigma_prime_pow hQ 2] at h2
    rw [h2, ← Nat.mul_assoc (sigma M)] at h1
    rw [← h1, ← hfac]; exact hperf.2.2
  have hpow_comm : ∀ (a m n : Nat), (a ^ m) ^ n = (a ^ n) ^ m := fun a m n => by
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
  by_cases hP_dvd : P ∣ sigmaPow Q 2
  · -- Subcase 2a: P ∣ Q^2 + Q + 1 (the bottleneck case: Q^21 < 24576 N^4 and (PQ)^25 < 5^25 N^12!)
    have hQ_nd_P1 : ¬ Q ∣ P + 1 := zelinsky_lemma1 hQ3 hQ_odd hP3 hP_odd hP_dvd
    rcases hP_dvd with ⟨u, hu⟩
    have hu_pos : 1 ≤ u := by
      rcases Nat.eq_zero_or_pos u with rfl | h
      · have := sigmaPow_pos Q 2; rw [hu] at this; simp at this
      · exact h
    have hQ2_dvd_sigM : Q ^ 2 ∣ sigma M := by
      have h1 : Q ^ 2 ∣ sigma M * ((P + 1) * sigmaPow Q 2) :=
        ⟨2 * M * P, by
          calc sigma M * ((P + 1) * sigmaPow Q 2)
              = sigma M * (P + 1) * sigmaPow Q 2 := by ac_rfl
            _ = 2 * (M * (P * Q ^ 2)) := hsig_N
            _ = Q ^ 2 * (2 * M * P) := by ac_rfl⟩
      have hcop_Q2 : Nat.gcd (Q ^ 2) ((P + 1) * sigmaPow Q 2) = 1 :=
        Nat.Coprime.mul_right
          (Nat.Coprime.pow_left 2 (prime_coprime_of_not_dvd hQ hQ_nd_P1))
          (coprime_prime_pow_sigmaPow hQ 2)
      exact Nat.Coprime.dvd_of_dvd_mul_right hcop_Q2 h1
    rcases hQ2_dvd_sigM with ⟨v, hv⟩
    have hv_pos : 1 ≤ v := by
      rcases Nat.eq_zero_or_pos v with rfl | h
      · have := sigma_pos hM; rw [hv] at this; simp at this
      · exact h
    have h2M : 2 * M = u * v * (P + 1) := by
      have hmul : (P * Q ^ 2) * (2 * M) = (P * Q ^ 2) * (u * v * (P + 1)) := by
        calc (P * Q ^ 2) * (2 * M) = 2 * (M * (P * Q ^ 2)) := by ac_rfl
          _ = sigma M * (P + 1) * sigmaPow Q 2 := hsig_N.symm
          _ = (Q ^ 2 * v) * (P + 1) * (P * u) := by rw [hv, hu]
          _ = (P * Q ^ 2) * (u * v * (P + 1)) := by ac_rfl
      exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
    have hQ4Pv : Q ^ 4 * P * v < 2 * N := by
      have h2N : 2 * N = Q ^ 2 * sigmaPow Q 2 * v * (P + 1) := by
        calc 2 * N = (P * Q ^ 2) * (2 * M) := by rw [hfac]; ac_rfl
          _ = (P * Q ^ 2) * (u * v * (P + 1)) := by rw [h2M]
          _ = Q ^ 2 * (P * u) * v * (P + 1) := by ac_rfl
          _ = Q ^ 2 * sigmaPow Q 2 * v * (P + 1) := by rw [← hu]
      rw [h2N]
      have h1 : Q ^ 4 < Q ^ 2 * sigmaPow Q 2 := by
        rw [show 4 = 2 + 2 by decide, Nat.pow_add]
        exact Nat.mul_lt_mul_of_pos_left (sigmaPow_gt_pow (by decide)) (Nat.pow_pos (by omega))
      calc Q ^ 4 * P * v = Q ^ 4 * (v * P) := by ac_rfl
        _ < (Q ^ 2 * sigmaPow Q 2) * (v * (P + 1)) :=
            Nat.mul_lt_mul_of_lt_of_lt h1 (Nat.mul_lt_mul_of_pos_left (by omega) hv_pos)
        _ = Q ^ 2 * sigmaPow Q 2 * v * (P + 1) := by ac_rfl
    have hvQ5 : v * Q ^ 5 < 2 * N := by
      calc v * Q ^ 5 = Q ^ 4 * Q * v := by rw [show 5 = 4 + 1 by decide, Nat.pow_succ]; ac_rfl
        _ < Q ^ 4 * P * v := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hQP (Nat.pow_pos (by omega))) hv_pos
        _ < 2 * N := hQ4Pv
    have hQv4 : Q < 1536 * v ^ 4 :=
      two_factor_supply_gap hperf hM hB_gt1 hQ3 hQP hQ hQ (Nat.le_refl Q) (Nat.le_refl Q)
        hfac hcop_MB hB_rat hM_lt (by rw [hv, Nat.pow_two]; ac_rfl)
    refine ⟨p2_of_vQ5_and_Q_v4 hv_pos (by omega) hvQ5 hQv4, ?_⟩
    -- Exact bottleneck identity: 2^13 * (P*Q)^25 < 2^12 * 1536^3 * 3^13 * N^12 < 2^13 * 5^25 * N^12
    have h2P_3Q2 : 2 * P < 3 * Q ^ 2 := by
      have h1 := two_mul_sigmaPow_lt (e := 2) hQ3
      rw [hu] at h1
      have hle : 2 * P ≤ 2 * (P * u) := Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right P hu_pos)
      omega
    have h12 := Nat.pow_lt_pow_left hQ4Pv (by decide : 12 ≠ 0)
    have h3 := Nat.pow_lt_pow_left hQv4 (by decide : 3 ≠ 0)
    have h13 := Nat.pow_lt_pow_left h2P_3Q2 (by decide : 13 ≠ 0)
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_pow] at h12
    rw [Nat.mul_pow, ← Nat.pow_mul] at h3
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul] at h13
    have hmul : (2 ^ 13 * v ^ 12 * Q ^ 26) * (P * Q) ^ 25 < (2 ^ 13 * v ^ 12 * Q ^ 26) * (5 ^ 25 * N ^ 12) := by
      calc (2 ^ 13 * v ^ 12 * Q ^ 26) * (P * Q) ^ 25
          = ((Q ^ 48 * P ^ 12 * v ^ 12) * Q ^ 3) * (2 ^ 13 * P ^ 13) := by
            rw [Nat.mul_pow]
            have hQ51 : Q ^ 26 * Q ^ 25 = Q ^ 48 * Q ^ 3 := by rw [← Nat.pow_add, ← Nat.pow_add]
            have hP25 : P ^ 25 = P ^ 12 * P ^ 13 := by rw [← Nat.pow_add]
            rw [hP25]
            calc 2 ^ 13 * v ^ 12 * Q ^ 26 * (P ^ 12 * P ^ 13 * Q ^ 25)
                = (Q ^ 26 * Q ^ 25) * P ^ 12 * v ^ 12 * 2 ^ 13 * P ^ 13 := by ac_rfl
              _ = (Q ^ 48 * Q ^ 3) * P ^ 12 * v ^ 12 * 2 ^ 13 * P ^ 13 := by rw [hQ51]
              _ = ((Q ^ 48 * P ^ 12 * v ^ 12) * Q ^ 3) * (2 ^ 13 * P ^ 13) := by ac_rfl
        _ < ((2 ^ 12 * N ^ 12) * (1536 ^ 3 * v ^ 12)) * (3 ^ 13 * Q ^ 26) :=
            Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h12 h3) h13
        _ = (v ^ 12 * Q ^ 26) * ((2 ^ 12 * 1536 ^ 3 * 3 ^ 13) * N ^ 12) := by ac_rfl
        _ < (v ^ 12 * Q ^ 26) * ((2 ^ 13 * 5 ^ 25) * N ^ 12) := by
            have hcoeff : 2 ^ 12 * 1536 ^ 3 * 3 ^ 13 < 2 ^ 13 * 5 ^ 25 := by decide
            exact Nat.mul_lt_mul_of_pos_left
              (Nat.mul_lt_mul_of_pos_right hcoeff (Nat.pow_pos hperf.1))
              (Nat.mul_pos (Nat.pow_pos hv_pos) (Nat.pow_pos (by omega)))
        _ = (2 ^ 13 * v ^ 12 * Q ^ 26) * (5 ^ 25 * N ^ 12) := by ac_rfl
    exact Nat.lt_of_mul_lt_mul_left hmul
  · -- Subcase 2b: P ∤ Q^2 + Q + 1!
    have hP_nd_P1 : ¬ P ∣ P + 1 := fun h => by
      have := (Nat.dvd_add_right (Nat.dvd_refl P)).mp h
      have := Nat.le_of_dvd (by decide : 0 < 1) this; omega
    have hP_dvd_sigM : P ∣ sigma M := by
      have h1 : P ∣ sigma M * ((P + 1) * sigmaPow Q 2) :=
        ⟨2 * M * Q ^ 2, by
          calc sigma M * ((P + 1) * sigmaPow Q 2)
              = sigma M * (P + 1) * sigmaPow Q 2 := by ac_rfl
            _ = 2 * (M * (P * Q ^ 2)) := hsig_N
            _ = P * (2 * M * Q ^ 2) := by ac_rfl⟩
      have hcop_P : Nat.gcd P ((P + 1) * sigmaPow Q 2) = 1 :=
        Nat.Coprime.mul_right (prime_coprime_of_not_dvd hP hP_nd_P1) (prime_coprime_of_not_dvd hP hP_dvd)
      exact Nat.Coprime.dvd_of_dvd_mul_right hcop_P h1
    rcases split_Q_val_P_succ hQ hQ3 hP_odd with hQ_nd_P1 | ⟨m, hm, hP1_eq, hQ_nd_m⟩ | ⟨m, hm, hP1_eq⟩
    · -- c = 0: Q ∤ (P + 1) => P * Q^2 ∣ sigma M => P^2 * Q^4 < 2 * N!
      have hPQ2_dvd : P * Q ^ 2 ∣ sigma M := by
        have h1 : P * Q ^ 2 ∣ sigma M * ((P + 1) * sigmaPow Q 2) :=
          ⟨2 * M, by
            calc sigma M * ((P + 1) * sigmaPow Q 2)
                = sigma M * (P + 1) * sigmaPow Q 2 := by ac_rfl
              _ = 2 * (M * (P * Q ^ 2)) := hsig_N
              _ = (P * Q ^ 2) * (2 * M) := by ac_rfl⟩
        have hcop_PQ2 : Nat.gcd (P * Q ^ 2) ((P + 1) * sigmaPow Q 2) = 1 :=
          Nat.Coprime.mul_left
            (Nat.Coprime.mul_right (prime_coprime_of_not_dvd hP hP_nd_P1) (prime_coprime_of_not_dvd hP hP_dvd))
            (Nat.Coprime.mul_right (Nat.Coprime.pow_left 2 (prime_coprime_of_not_dvd hQ hQ_nd_P1))
              (coprime_prime_pow_sigmaPow hQ 2))
        exact Nat.Coprime.dvd_of_dvd_mul_right hcop_PQ2 h1
      rcases hPQ2_dvd with ⟨v, hv⟩
      have hv_pos : 1 ≤ v := by
        rcases Nat.eq_zero_or_pos v with rfl | h
        · have := sigma_pos hM; rw [hv] at this; simp at this
        · exact h
      have h2M : 2 * M = v * (P + 1) * sigmaPow Q 2 := by
        have hmul : (P * Q ^ 2) * (2 * M) = (P * Q ^ 2) * (v * (P + 1) * sigmaPow Q 2) := by
          calc (P * Q ^ 2) * (2 * M) = 2 * (M * (P * Q ^ 2)) := by ac_rfl
            _ = (P * Q ^ 2 * v) * (P + 1) * sigmaPow Q 2 := by rw [← hsig_N, hv]
            _ = (P * Q ^ 2) * (v * (P + 1) * sigmaPow Q 2) := by ac_rfl
        exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
      have hP2Q4 : P ^ 2 * Q ^ 4 < 2 * N := by
        have h2N : 2 * N = v * (P * (P + 1)) * (Q ^ 2 * sigmaPow Q 2) := by
          calc 2 * N = (P * Q ^ 2) * (2 * M) := by rw [hfac]; ac_rfl
            _ = (P * Q ^ 2) * (v * (P + 1) * sigmaPow Q 2) := by rw [h2M]
            _ = v * (P * (P + 1)) * (Q ^ 2 * sigmaPow Q 2) := by ac_rfl
        rw [h2N]
        have h1 : P ^ 2 < P * (P + 1) := by rw [Nat.pow_two]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        have h2 : Q ^ 4 < Q ^ 2 * sigmaPow Q 2 := by
          rw [show 4 = 2 + 2 by decide, Nat.pow_add]
          exact Nat.mul_lt_mul_of_pos_left (sigmaPow_gt_pow (by decide)) (Nat.pow_pos (by omega))
        calc P ^ 2 * Q ^ 4 = 1 * P ^ 2 * Q ^ 4 := by simp
          _ ≤ v * P ^ 2 * Q ^ 4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hv_pos)
          _ = v * (P ^ 2 * Q ^ 4) := by ac_rfl
          _ < v * ((P * (P + 1)) * (Q ^ 2 * sigmaPow Q 2)) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h1 h2) hv_pos
          _ = v * (P * (P + 1)) * (Q ^ 2 * sigmaPow Q 2) := by ac_rfl
      have hQ6 : Q ^ 6 < 2 * N := by
        calc Q ^ 6 = Q ^ 2 * Q ^ 4 := by rw [← Nat.pow_add]
          _ < P ^ 2 * Q ^ 4 := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hQP (by decide)) (Nat.pow_pos (by omega))
          _ < 2 * N := hP2Q4
      refine ⟨p2_of_pow6_lt_2N hperf.1 hQ6, ?_⟩
      -- (P*Q)^12 = (P^2 Q^4)^3 * (P^3)^2 < (2N)^3 * (3N)^2 = 72 N^5
      have hPQ12 : (P * Q) ^ 12 < 72 * N ^ 5 := by
        have h3 := Nat.pow_lt_pow_left hP2Q4 (by decide : 3 ≠ 0)
        have h2 := Nat.pow_lt_pow_left hP3_3N (by decide : 2 ≠ 0)
        rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_pow] at h3
        rw [← Nat.pow_mul, Nat.mul_pow] at h2
        calc (P * Q) ^ 12 = (P ^ 6 * Q ^ 12) * P ^ 6 := by
              rw [Nat.mul_pow]; rw [show (12 : Nat) = 6 + 6 by decide, Nat.pow_add P 6 6]; ac_rfl
          _ < (2 ^ 3 * N ^ 3) * (3 ^ 2 * N ^ 2) := Nat.mul_lt_mul_of_lt_of_lt h3 h2
          _ = 72 * N ^ 5 := by rw [show (5 : Nat) = 3 + 2 by decide, Nat.pow_add]; grind
      have hpow12 : ((P * Q) ^ 25) ^ 12 < (5 ^ 25 * N ^ 12) ^ 12 := by
        have h25 := Nat.pow_lt_pow_left hPQ12 (by decide : 25 ≠ 0)
        rw [Nat.mul_pow 72] at h25
        have hpow_le : ∀ (a b c d : Nat), a * b ≤ c * d → (N ^ a) ^ b ≤ (N ^ c) ^ d := by
          intro a b c d hab; rw [← Nat.pow_mul, ← Nat.pow_mul]; exact Nat.pow_le_pow_right hperf.1 hab
        have hNpow : (N ^ 5) ^ 25 ≤ (N ^ 12) ^ 12 := hpow_le 5 25 12 12 (by decide)
        have hcoeff : 72 ^ 25 ≤ (5 ^ 25) ^ 12 := by
          have hbase : 72 ≤ 5 ^ 12 := by decide
          calc 72 ^ 25 ≤ (5 ^ 12) ^ 25 := Nat.pow_le_pow_left hbase 25
            _ = (5 ^ 25) ^ 12 := hpow_comm 5 12 25
        calc ((P * Q) ^ 25) ^ 12 = ((P * Q) ^ 12) ^ 25 := hpow_comm (P * Q) 25 12
          _ < 72 ^ 25 * (N ^ 5) ^ 25 := h25
          _ ≤ (5 ^ 25) ^ 12 * (N ^ 12) ^ 12 := Nat.mul_le_mul hcoeff hNpow
          _ = (5 ^ 25 * N ^ 12) ^ 12 := by rw [Nat.mul_pow]
      rcases Nat.lt_or_ge ((P * Q) ^ 25) (5 ^ 25 * N ^ 12) with hlt | hge
      · exact hlt
      · exfalso; have := Nat.pow_le_pow_left hge 12; omega
    · -- c = 1: P + 1 = 2 * m * Q, Q ∤ m => P * Q ∣ sigma M => m^2 * v * Q^5 < N, Q < 1536 * v^4!
      have hPQ_dvd : P * Q ∣ sigma M := by
        -- Cancel 2 * Q from hsig_N: sigma M * m * sigmaPow Q 2 = M * P * Q
        have hcancel : sigma M * (m * sigmaPow Q 2) = (P * Q) * M := by
          have h1 : (2 * Q) * (sigma M * (m * sigmaPow Q 2)) = (2 * Q) * ((P * Q) * M) := by
            calc (2 * Q) * (sigma M * (m * sigmaPow Q 2))
                = sigma M * (2 * m * Q) * sigmaPow Q 2 := by ac_rfl
              _ = sigma M * (P + 1) * sigmaPow Q 2 := by rw [← hP1_eq]
              _ = 2 * (M * (P * Q ^ 2)) := hsig_N
              _ = (2 * Q) * ((P * Q) * M) := by rw [Nat.pow_two]; ac_rfl
          exact Nat.eq_of_mul_eq_mul_left (by omega) h1
        have hP_nd_m : ¬ P ∣ m := fun h => by
          have hP1' : P + 1 = 2 * (m * Q) := by rw [hP1_eq]; ac_rfl
          have hmQ : 3 * m ≤ m * Q := by rw [Nat.mul_comm 3 m]; exact Nat.mul_le_mul_left m hQ3
          have := Nat.le_of_dvd (by omega) h; omega
        have hcop : Nat.gcd (P * Q) (m * sigmaPow Q 2) = 1 :=
          Nat.Coprime.mul_left
            (Nat.Coprime.mul_right (prime_coprime_of_not_dvd hP hP_nd_m) (prime_coprime_of_not_dvd hP hP_dvd))
            (Nat.Coprime.mul_right (prime_coprime_of_not_dvd hQ hQ_nd_m) (prime_coprime_of_not_dvd hQ (not_dvd_sigmaPow hQ 2)))
        exact Nat.Coprime.dvd_of_dvd_mul_right hcop ⟨M, hcancel⟩
      rcases hPQ_dvd with ⟨v, hv⟩
      have hv_pos : 1 ≤ v := by
        rcases Nat.eq_zero_or_pos v with rfl | h
        · have := sigma_pos hM; rw [hv] at this; simp at this
        · exact h
      have hM_eq : M = m * v * sigmaPow Q 2 := by
        have hmul : (2 * P * Q ^ 2) * M = (2 * P * Q ^ 2) * (m * v * sigmaPow Q 2) := by
          calc (2 * P * Q ^ 2) * M = 2 * (M * (P * Q ^ 2)) := by ac_rfl
            _ = sigma M * (P + 1) * sigmaPow Q 2 := hsig_N.symm
            _ = (P * Q * v) * (2 * m * Q) * sigmaPow Q 2 := by rw [hv, hP1_eq]
            _ = (2 * P * Q ^ 2) * (m * v * sigmaPow Q 2) := by rw [Nat.pow_two]; ac_rfl
        exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) hmul
      have hm2vQ5 : m ^ 2 * v * Q ^ 5 < N := by
        have hN_eq : N = P * m * v * Q ^ 2 * sigmaPow Q 2 := by
          rw [hfac, hM_eq]; ac_rfl
        rw [hN_eq]
        have hPmQ : m * Q < P := by
          have hP1' : P + 1 = 2 * (m * Q) := by rw [hP1_eq]; ac_rfl
          have : 1 ≤ m * Q := Nat.mul_pos hm (by omega)
          omega
        have hsigQ : Q ^ 2 < sigmaPow Q 2 := sigmaPow_gt_pow (by decide)
        calc m ^ 2 * v * Q ^ 5 = (m * Q) * m * v * Q ^ 2 * Q ^ 2 := by
              rw [show 5 = 1 + 2 + 2 by decide, Nat.pow_add, Nat.pow_add, Nat.pow_one, Nat.pow_two]; ac_rfl
          _ < P * m * v * Q ^ 2 * sigmaPow Q 2 := by
              have h1 : (m * Q) * Q ^ 2 < P * sigmaPow Q 2 := Nat.mul_lt_mul_of_lt_of_lt hPmQ hsigQ
              calc (m * Q) * m * v * Q ^ 2 * Q ^ 2
                  = (m * v * Q ^ 2) * ((m * Q) * Q ^ 2) := by ac_rfl
                _ < (m * v * Q ^ 2) * (P * sigmaPow Q 2) :=
                    Nat.mul_lt_mul_of_pos_left h1 (Nat.mul_pos (Nat.mul_pos hm hv_pos) (Nat.pow_pos (by omega)))
                _ = P * m * v * Q ^ 2 * sigmaPow Q 2 := by ac_rfl
      have hvQ5 : v * Q ^ 5 < 2 * N := by
        have h1 : 1 ≤ m ^ 2 := Nat.pow_pos hm
        have : v * Q ^ 5 ≤ m ^ 2 * v * Q ^ 5 := by
          calc v * Q ^ 5 = 1 * (v * Q ^ 5) := (Nat.one_mul _).symm
            _ ≤ m ^ 2 * (v * Q ^ 5) := Nat.mul_le_mul_right _ h1
            _ = m ^ 2 * v * Q ^ 5 := by ac_rfl
        omega
      have hQv4 : Q < 1536 * v ^ 4 :=
        two_factor_supply_gap hperf hM hB_gt1 hQ3 hQP hP hQ (by omega) (Nat.le_refl Q)
          hfac hcop_MB hB_rat hM_lt (by rw [hv]; ac_rfl)
      refine ⟨p2_of_vQ5_and_Q_v4 hv_pos (by omega) hvQ5 hQv4, ?_⟩
      -- Top-two product: (PQ)^39 < 393216^3 * 243 * N^17 => (PQ)^25 < 5^25 * N^12
      have hPQ_2mQ2 : P * Q < 2 * m * Q ^ 2 := by
        rw [Nat.pow_two]; have : P < 2 * m * Q := by omega
        calc P * Q < (2 * m * Q) * Q := Nat.mul_lt_mul_of_pos_right this (by omega)
          _ = 2 * m * (Q * Q) := by ac_rfl
      have hPQ8 : (P * Q) ^ 8 * Q ^ 5 < 393216 * N ^ 4 := by
        have h2 : (P * Q) ^ 2 * (v * Q) < 4 * N := by
          have hsq := Nat.pow_lt_pow_left hPQ_2mQ2 (by decide : 2 ≠ 0)
          rw [Nat.mul_pow (2 * m), Nat.mul_pow 2, ← Nat.pow_mul Q] at hsq
          calc (P * Q) ^ 2 * (v * Q)
              < (2 ^ 2 * m ^ 2 * Q ^ 4) * (v * Q) := Nat.mul_lt_mul_of_pos_right hsq (Nat.mul_pos hv_pos (by omega))
            _ = 4 * (m ^ 2 * v * Q ^ 5) := by
                rw [Nat.pow_succ Q 4]; grind
            _ < 4 * N := Nat.mul_lt_mul_of_pos_left hm2vQ5 (by decide)
        have h4 := Nat.pow_lt_pow_left h2 (by decide : 4 ≠ 0)
        rw [Nat.mul_pow ((P * Q) ^ 2), ← Nat.pow_mul (P * Q), Nat.mul_pow v, Nat.mul_pow 4] at h4
        have hmul : v ^ 4 * ((P * Q) ^ 8 * Q ^ 5) < v ^ 4 * (393216 * N ^ 4) := by
          calc v ^ 4 * ((P * Q) ^ 8 * Q ^ 5)
              = ((P * Q) ^ 8 * (v ^ 4 * Q ^ 4)) * Q := by
                rw [Nat.pow_succ Q 4]; ac_rfl
            _ < (4 ^ 4 * N ^ 4) * (1536 * v ^ 4) := Nat.mul_lt_mul_of_lt_of_lt h4 hQv4
            _ = v ^ 4 * (393216 * N ^ 4) := by
                have : 4 ^ 4 * 1536 = 393216 := by decide
                rw [← this]; ac_rfl
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hPQ39 : (P * Q) ^ 39 < 393216 ^ 3 * 243 * N ^ 17 := by
        have h3 := Nat.pow_lt_pow_left hPQ8 (by decide : 3 ≠ 0)
        have h5 := Nat.pow_lt_pow_left hP3_3N (by decide : 5 ≠ 0)
        rw [Nat.mul_pow ((P * Q) ^ 8), ← Nat.pow_mul (P * Q), ← Nat.pow_mul Q, Nat.mul_pow 393216, ← Nat.pow_mul N] at h3
        rw [← Nat.pow_mul P, Nat.mul_pow 3] at h5
        have hmul : Q ^ 15 * (P * Q) ^ 39 < Q ^ 15 * (393216 ^ 3 * 243 * N ^ 17) := by
          calc Q ^ 15 * (P * Q) ^ 39
              = ((P * Q) ^ 24 * Q ^ 15) * (P ^ 15 * Q ^ 15) := by
                have h39 : (P * Q) ^ 39 = (P * Q) ^ 24 * (P * Q) ^ 15 := by rw [← Nat.pow_add]
                rw [h39, Nat.mul_pow P Q 15]; ac_rfl
            _ = ((P * Q) ^ 24 * Q ^ 15) * P ^ 15 * Q ^ 15 := by ac_rfl
            _ < ((393216 ^ 3 * N ^ 12) * (3 ^ 5 * N ^ 5)) * Q ^ 15 :=
                Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_lt_of_lt h3 h5) (Nat.pow_pos (by omega))
            _ = Q ^ 15 * (393216 ^ 3 * 243 * N ^ 17) := by
                have h243 : 3 ^ 5 = 243 := by decide
                have hN17 : N ^ 12 * N ^ 5 = N ^ 17 := by rw [← Nat.pow_add]
                rw [h243]
                calc 393216 ^ 3 * N ^ 12 * (243 * N ^ 5) * Q ^ 15
                    = Q ^ 15 * (393216 ^ 3 * 243 * (N ^ 12 * N ^ 5)) := by ac_rfl
                  _ = Q ^ 15 * (393216 ^ 3 * 243 * N ^ 17) := by rw [hN17]
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hpow39 : ((P * Q) ^ 25) ^ 39 < (5 ^ 25 * N ^ 12) ^ 39 := by
        have h25 := Nat.pow_lt_pow_left hPQ39 (by decide : 25 ≠ 0)
        rw [Nat.mul_pow (393216 ^ 3 * 243)] at h25
        have hpow_le : ∀ (a b c d : Nat), a * b ≤ c * d → (N ^ a) ^ b ≤ (N ^ c) ^ d := by
          intro a b c d hab; rw [← Nat.pow_mul, ← Nat.pow_mul]; exact Nat.pow_le_pow_right hperf.1 hab
        have hNpow : (N ^ 17) ^ 25 ≤ (N ^ 12) ^ 39 := hpow_le 17 25 12 39 (by decide)
        have hcoeff : (393216 ^ 3 * 243) ^ 25 ≤ (5 ^ 25) ^ 39 := by
          have hbase : 393216 ^ 3 * 243 ≤ 5 ^ 39 := by decide
          calc (393216 ^ 3 * 243) ^ 25 ≤ (5 ^ 39) ^ 25 := Nat.pow_le_pow_left hbase 25
            _ = (5 ^ 25) ^ 39 := hpow_comm 5 39 25
        calc ((P * Q) ^ 25) ^ 39 = ((P * Q) ^ 39) ^ 25 := hpow_comm (P * Q) 25 39
          _ < (393216 ^ 3 * 243) ^ 25 * (N ^ 17) ^ 25 := h25
          _ ≤ (5 ^ 25) ^ 39 * (N ^ 12) ^ 39 := Nat.mul_le_mul hcoeff hNpow
          _ = (5 ^ 25 * N ^ 12) ^ 39 := by rw [Nat.mul_pow]
      rcases Nat.lt_or_ge ((P * Q) ^ 25) (5 ^ 25 * N ^ 12) with hlt | hge
      · exact hlt
      · exfalso; have := Nat.pow_le_pow_left hge 39; omega
    · -- c = 2: P + 1 = 2 * m * Q^2 => P ∣ sigma M => m^2 * v * Q^6 < N, Q < 24 * v^2!
      rcases hP_dvd_sigM with ⟨v, hv⟩
      have hv_pos : 1 ≤ v := by
        rcases Nat.eq_zero_or_pos v with rfl | h
        · have := sigma_pos hM; rw [hv] at this; simp at this
        · exact h
      have hM_eq : M = m * v * sigmaPow Q 2 := by
        have hmul : (2 * P * Q ^ 2) * M = (2 * P * Q ^ 2) * (m * v * sigmaPow Q 2) := by
          calc (2 * P * Q ^ 2) * M = 2 * (M * (P * Q ^ 2)) := by ac_rfl
            _ = sigma M * (P + 1) * sigmaPow Q 2 := hsig_N.symm
            _ = (P * v) * (2 * m * Q ^ 2) * sigmaPow Q 2 := by rw [hv, hP1_eq]
            _ = (2 * P * Q ^ 2) * (m * v * sigmaPow Q 2) := by ac_rfl
        exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) hmul
      have hm2vQ6 : m ^ 2 * v * Q ^ 6 < N := by
        have hN_eq : N = P * m * v * Q ^ 2 * sigmaPow Q 2 := by rw [hfac, hM_eq]; ac_rfl
        rw [hN_eq]
        have hPmQ2 : m * Q ^ 2 < P := by
          have hP1' : P + 1 = 2 * (m * Q ^ 2) := by rw [hP1_eq]; ac_rfl
          have : 1 ≤ m * Q ^ 2 := Nat.mul_pos hm (Nat.pow_pos (by omega))
          omega
        have hsigQ : Q ^ 2 < sigmaPow Q 2 := sigmaPow_gt_pow (by decide)
        calc m ^ 2 * v * Q ^ 6 = (m * Q ^ 2) * m * v * Q ^ 2 * Q ^ 2 := by
              rw [show 6 = 2 + 2 + 2 by decide, Nat.pow_add, Nat.pow_add, Nat.pow_two m]; ac_rfl
          _ < P * m * v * Q ^ 2 * sigmaPow Q 2 := by
              have h1 : (m * Q ^ 2) * Q ^ 2 < P * sigmaPow Q 2 := Nat.mul_lt_mul_of_lt_of_lt hPmQ2 hsigQ
              calc (m * Q ^ 2) * m * v * Q ^ 2 * Q ^ 2
                  = (m * v * Q ^ 2) * ((m * Q ^ 2) * Q ^ 2) := by ac_rfl
                _ < (m * v * Q ^ 2) * (P * sigmaPow Q 2) :=
                    Nat.mul_lt_mul_of_pos_left h1 (Nat.mul_pos (Nat.mul_pos hm hv_pos) (Nat.pow_pos (by omega)))
                _ = P * m * v * Q ^ 2 * sigmaPow Q 2 := by ac_rfl
      have hQ6 : Q ^ 6 < 2 * N := by
        have h1 : 1 ≤ m ^ 2 * v := Nat.mul_pos (Nat.pow_pos hm) hv_pos
        have : Q ^ 6 ≤ m ^ 2 * v * Q ^ 6 := Nat.le_mul_of_pos_left _ h1
        omega
      have hQv2 : Q < 24 * v ^ 2 := by
        have := one_factor_supply_gap (c := 1) (v := v) hperf hM hB_gt1 hQ3 hP (by omega) (by decide)
          hfac hcop_MB hB_rat hM_lt (by rw [hv, Nat.one_mul, Nat.mul_comm])
        simpa using this
      refine ⟨p2_of_pow6_lt_2N hperf.1 hQ6, ?_⟩
      -- Top-two product: (PQ)^15 < 384^3 * 3 * N^7 => (PQ)^25 < 5^25 * N^12
      have hPQ_2mQ3 : P * Q < 2 * m * Q ^ 3 := by
        have : P < 2 * m * Q ^ 2 := by omega
        calc P * Q < (2 * m * Q ^ 2) * Q := Nat.mul_lt_mul_of_pos_right this (by omega)
          _ = 2 * m * Q ^ 3 := by rw [Nat.pow_succ Q 2]; ac_rfl
      have hPQ4 : (P * Q) ^ 4 * Q < 384 * N ^ 2 := by
        have h2 : (P * Q) ^ 2 * v < 4 * N := by
          have hsq := Nat.pow_lt_pow_left hPQ_2mQ3 (by decide : 2 ≠ 0)
          rw [Nat.mul_pow (2 * m), Nat.mul_pow 2, ← Nat.pow_mul Q] at hsq
          calc (P * Q) ^ 2 * v < (2 ^ 2 * m ^ 2 * Q ^ 6) * v := Nat.mul_lt_mul_of_pos_right hsq hv_pos
            _ = 4 * (m ^ 2 * v * Q ^ 6) := by grind
            _ < 4 * N := Nat.mul_lt_mul_of_pos_left hm2vQ6 (by decide)
        have h4 := Nat.pow_lt_pow_left h2 (by decide : 2 ≠ 0)
        rw [Nat.mul_pow ((P * Q) ^ 2), ← Nat.pow_mul (P * Q), Nat.mul_pow 4] at h4
        have hmul : v ^ 2 * ((P * Q) ^ 4 * Q) < v ^ 2 * (384 * N ^ 2) := by
          calc v ^ 2 * ((P * Q) ^ 4 * Q)
              = ((P * Q) ^ 4 * v ^ 2) * Q := by ac_rfl
            _ < (4 ^ 2 * N ^ 2) * (24 * v ^ 2) := Nat.mul_lt_mul_of_lt_of_lt h4 hQv2
            _ = v ^ 2 * (384 * N ^ 2) := by grind
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hPQ15 : (P * Q) ^ 15 < 384 ^ 3 * 3 * N ^ 7 := by
        have h3 := Nat.pow_lt_pow_left hPQ4 (by decide : 3 ≠ 0)
        rw [Nat.mul_pow ((P * Q) ^ 4), ← Nat.pow_mul (P * Q), Nat.mul_pow 384, ← Nat.pow_mul N] at h3
        have hmul : Q ^ 3 * (P * Q) ^ 15 < Q ^ 3 * (384 ^ 3 * 3 * N ^ 7) := by
          calc Q ^ 3 * (P * Q) ^ 15
              = ((P * Q) ^ 12 * Q ^ 3) * P ^ 3 * Q ^ 3 := by
                have h15 : (P * Q) ^ 15 = (P * Q) ^ 12 * (P * Q) ^ 3 := by rw [← Nat.pow_add]
                rw [h15, Nat.mul_pow P Q 3]; ac_rfl
            _ < ((384 ^ 3 * N ^ 6) * (3 * N)) * Q ^ 3 :=
                Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_lt_of_lt h3 hP3_3N) (Nat.pow_pos (by omega))
            _ = Q ^ 3 * (384 ^ 3 * 3 * N ^ 7) := by
                rw [Nat.pow_succ N 6]; ac_rfl
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hpow15 : ((P * Q) ^ 25) ^ 15 < (5 ^ 25 * N ^ 12) ^ 15 := by
        have h25 := Nat.pow_lt_pow_left hPQ15 (by decide : 25 ≠ 0)
        rw [Nat.mul_pow (384 ^ 3 * 3)] at h25
        have hpow_le : ∀ (a b c d : Nat), a * b ≤ c * d → (N ^ a) ^ b ≤ (N ^ c) ^ d := by
          intro a b c d hab; rw [← Nat.pow_mul, ← Nat.pow_mul]; exact Nat.pow_le_pow_right hperf.1 hab
        have hNpow : (N ^ 7) ^ 25 ≤ (N ^ 12) ^ 15 := hpow_le 7 25 12 15 (by decide)
        have hcoeff : (384 ^ 3 * 3) ^ 25 ≤ (5 ^ 25) ^ 15 := by
          have hbase : 384 ^ 3 * 3 ≤ 5 ^ 15 := by decide
          calc (384 ^ 3 * 3) ^ 25 ≤ (5 ^ 15) ^ 25 := Nat.pow_le_pow_left hbase 25
            _ = (5 ^ 25) ^ 15 := hpow_comm 5 15 25
        calc ((P * Q) ^ 25) ^ 15 = ((P * Q) ^ 15) ^ 25 := hpow_comm (P * Q) 25 15
          _ < (384 ^ 3 * 3) ^ 25 * (N ^ 7) ^ 25 := h25
          _ ≤ (5 ^ 25) ^ 15 * (N ^ 12) ^ 15 := Nat.mul_le_mul hcoeff hNpow
          _ = (5 ^ 25 * N ^ 12) ^ 15 := by rw [Nat.mul_pow]
      rcases Nat.lt_or_ge ((P * Q) ^ 25) (5 ^ 25 * N ^ 12) with hlt | hge
      · exact hlt
      · exfalso; have := Nat.pow_le_pow_left hge 15; omega

/-- Helper: Case 3 (neither P nor Q is special, a_P = a_Q = 2, N = M * (P^2 * Q^2)) gives BOTH
    `Q^21 < 24576 * N^4` AND `(P * Q)^25 < 5^25 * N^12`. -/
theorem case3_bounds {N Q P M : Nat}
    (hperf : IsOddPerfect N)
    (hQ : IsPrime Q) (hQ3 : 3 ≤ Q) (hP : IsPrime P) (hQP : Q < P) (hM : 0 < M)
    (hfac : N = M * (P ^ 2 * Q ^ 2))
    (hcop_MP : Nat.gcd M (P ^ 2) = 1) (hcop_MQ : Nat.gcd M (Q ^ 2) = 1)
    (hM_lt : ∀ r, IsPrime r → r ∣ M → r < Q) :
    Q ^ 21 < 24576 * N ^ 4 ∧ (P * Q) ^ 25 < 5 ^ 25 * N ^ 12 := by
  have hQ_odd : Q % 2 = 1 := by
    have hd : Q ∣ N := ⟨M * P ^ 2 * Q, by rw [hfac, Nat.pow_two Q]; ac_rfl⟩
    rcases hd with ⟨k, hk⟩; by_cases h : Q % 2 = 1; (· exact h)
    exfalso; have h0 : Q % 2 = 0 := by omega
    have : N % 2 = 0 := by rw [hk, Nat.mul_mod, h0, Nat.zero_mul]
    have := hperf.2.1; omega
  have hP_odd : P % 2 = 1 := by
    have hd : P ∣ N := ⟨M * Q ^ 2 * P, by rw [hfac, Nat.pow_two P]; ac_rfl⟩
    rcases hd with ⟨k, hk⟩; by_cases h : P % 2 = 1; (· exact h)
    exfalso; have h0 : P % 2 = 0 := by omega
    have : N % 2 = 0 := by rw [hk, Nat.mul_mod, h0, Nat.zero_mul]
    have := hperf.2.1; omega
  have hP3 : 3 ≤ P := odd_prime_ge_three hP hP_odd
  have hcop_PQ : Nat.gcd (P ^ 2) (Q ^ 2) = 1 :=
    Nat.Coprime.pow_left 2 (Nat.Coprime.pow_right 2 (prime_coprime_of_ne hP hQ (by omega)))
  have hcop_MB : Nat.gcd M (P ^ 2 * Q ^ 2) = 1 := Nat.Coprime.mul_right hcop_MP hcop_MQ
  have hB_gt1 : 1 < P ^ 2 * Q ^ 2 := by
    have : 9 * 9 ≤ P ^ 2 * Q ^ 2 := Nat.mul_le_mul (by rw [Nat.pow_two]; exact Nat.mul_le_mul hP3 hP3)
      (by rw [Nat.pow_two]; exact Nat.mul_le_mul hQ3 hQ3); omega
  have hB_rat : sigma (P ^ 2 * Q ^ 2) * (Q - 1) ^ 2 < (P ^ 2 * Q ^ 2) * Q ^ 2 := by
    have := top_two_block_ratio (aQ := 2) (aP := 2) hQ hP hQ3 hQP
    rw [Nat.mul_comm (Q ^ 2) (P ^ 2)] at this; exact this
  have hsig_N : sigma M * sigmaPow P 2 * sigmaPow Q 2 = 2 * (M * (P ^ 2 * Q ^ 2)) := by
    have h1 := sigma_mul_coprime hM (by omega : 0 < P ^ 2 * Q ^ 2) hcop_MB
    have h2 := sigma_mul_coprime (Nat.pow_pos (by omega : 0 < P)) (Nat.pow_pos (by omega : 0 < Q)) hcop_PQ
    rw [sigma_prime_pow hP 2, sigma_prime_pow hQ 2] at h2
    rw [h2, ← Nat.mul_assoc (sigma M)] at h1
    rw [← h1, ← hfac]; exact hperf.2.2
  have hpow_comm : ∀ (a m n : Nat), (a ^ m) ^ n = (a ^ n) ^ m := fun a m n => by
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
  -- P^4 < 2*N always:
  have hP4_2N : P ^ 4 < 2 * N := by
    have hdiv : P ^ 2 * sigmaPow P 2 ∣ 2 * N := by
      have hcop := coprime_prime_pow_sigmaPow hP 2
      have hd1 : P ^ 2 ∣ 2 * N := ⟨2 * M * Q ^ 2, by rw [hfac]; ac_rfl⟩
      have hd2 : sigmaPow P 2 ∣ 2 * N := ⟨sigma M * sigmaPow Q 2, by rw [hfac, ← hsig_N]; ac_rfl⟩
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hd1 hd2
    have hle := Nat.le_of_dvd (by have := hperf.1; omega) hdiv
    have hgt : P ^ 4 < P ^ 2 * sigmaPow P 2 := by
      rw [show 4 = 2 + 2 by decide, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_left (sigmaPow_gt_pow (by decide)) (Nat.pow_pos (by omega))
    omega
  -- Helper: from Q^6 < 2*N (and P^4 < 2*N), get BOTH bounds!
  have hfrom_Q6 : Q ^ 6 < 2 * N → Q ^ 21 < 24576 * N ^ 4 ∧ (P * Q) ^ 25 < 5 ^ 25 * N ^ 12 := by
    intro hQ6
    refine ⟨p2_of_pow6_lt_2N hperf.1 hQ6, ?_⟩
    have hPQ12 : (P * Q) ^ 12 < 32 * N ^ 5 := by
      have h3 := Nat.pow_lt_pow_left hP4_2N (by decide : 3 ≠ 0)
      have h2 := Nat.pow_lt_pow_left hQ6 (by decide : 2 ≠ 0)
      rw [← Nat.pow_mul, Nat.mul_pow] at h3 h2
      calc (P * Q) ^ 12 = P ^ 12 * Q ^ 12 := Nat.mul_pow P Q 12
        _ < (2 ^ 3 * N ^ 3) * (2 ^ 2 * N ^ 2) := Nat.mul_lt_mul_of_lt_of_lt h3 h2
        _ = 32 * N ^ 5 := by rw [show (5 : Nat) = 3 + 2 by decide, Nat.pow_add]; grind
    have hpow12 : ((P * Q) ^ 25) ^ 12 < (5 ^ 25 * N ^ 12) ^ 12 := by
      have h25 := Nat.pow_lt_pow_left hPQ12 (by decide : 25 ≠ 0)
      rw [Nat.mul_pow 32, ← Nat.pow_mul N] at h25
      have hNpow : N ^ (5 * 25) ≤ N ^ (12 * 12) := Nat.pow_le_pow_right hperf.1 (by decide)
      have hcoeff : 32 ^ 25 ≤ (5 ^ 25) ^ 12 := by
        have hbase : 32 ≤ 5 ^ 12 := by decide
        calc 32 ^ 25 ≤ (5 ^ 12) ^ 25 := Nat.pow_le_pow_left hbase 25
          _ = (5 ^ 25) ^ 12 := hpow_comm 5 12 25
      calc ((P * Q) ^ 25) ^ 12 = ((P * Q) ^ 12) ^ 25 := hpow_comm (P * Q) 25 12
        _ < 32 ^ 25 * N ^ (5 * 25) := h25
        _ ≤ (5 ^ 25) ^ 12 * N ^ (12 * 12) := Nat.mul_le_mul hcoeff hNpow
        _ = (5 ^ 25 * N ^ 12) ^ 12 := by rw [Nat.mul_pow, ← Nat.pow_mul N 12 12]
    rcases Nat.lt_or_ge ((P * Q) ^ 25) (5 ^ 25 * N ^ 12) with hlt | hge
    · exact hlt
    · exfalso; have := Nat.pow_le_pow_left hge 12; omega
  -- Note: sigmaPow P 2 and sigmaPow Q 2 are both odd, so 2 ∣ sigma M!
  have h2_dvd_sigM : 2 ∣ sigma M := by
    have hodd_P : sigmaPow P 2 % 2 = 1 := sigmaPow_even_odd hP_odd 1
    have hodd_Q : sigmaPow Q 2 % 2 = 1 := sigmaPow_even_odd hQ_odd 1
    have h2 : (sigma M * sigmaPow P 2 * sigmaPow Q 2) % 2 = 0 := by rw [hsig_N]; omega
    rw [Nat.mul_mod (sigma M * sigmaPow P 2), Nat.mul_mod (sigma M), hodd_P, hodd_Q] at h2
    exact Nat.dvd_of_mod_eq_zero (by omega)
  by_cases hP_dvd : P ∣ sigmaPow Q 2
  · by_cases hQ_dvd : Q ∣ sigmaPow P 2
    · -- Subcase 3c: P ∣ sigmaPow Q 2 and Q ∣ sigmaPow P 2!
      -- Since P > Q ≥ 3, P^2 > Q^2 + Q + 1, so P ∥ sigmaPow Q 2 (i.e. ¬ P^2 ∣ sigmaPow Q 2)!
      have hP2_nd : ¬ P ^ 2 ∣ sigmaPow Q 2 := by
        intro hd
        have hle := Nat.le_of_dvd (sigmaPow_pos Q 2) hd
        have hgt : sigmaPow Q 2 < P ^ 2 := by
          rw [sigmaPow_two, Nat.pow_two, Nat.pow_two]
          have hPge : Q + 2 ≤ P := by omega
          have : (Q + 2) * (Q + 2) ≤ P * P := Nat.mul_le_mul hPge hPge
          grind
        omega
      rcases hP_dvd with ⟨u, hu⟩
      have hu_pos : 1 ≤ u := by
        rcases Nat.eq_zero_or_pos u with rfl | h
        · have := sigmaPow_pos Q 2; rw [hu] at this; simp at this
        · exact h
      have hP_nd_u : ¬ P ∣ u := fun ⟨k, hk⟩ => hP2_nd ⟨k, by rw [hu, hk, Nat.pow_two]; ac_rfl⟩
      by_cases hQ2_dvd : Q ^ 2 ∣ sigmaPow P 2
      · -- Subcase 3c(ii): Q^2 ∣ sigmaPow P 2!
        rcases hQ2_dvd with ⟨u', hu'⟩
        have hu'_pos : 1 ≤ u' := by
          rcases Nat.eq_zero_or_pos u' with rfl | h
          · have := sigmaPow_pos P 2; rw [hu'] at this; simp at this
          · exact h
        -- Cancel P * Q^2 from hsig_N: sigma M * (u' * u) = 2 * M * P!
        have hcancel : sigma M * (u' * u) = 2 * P * M := by
          have h1 : (P * Q ^ 2) * (sigma M * (u' * u)) = (P * Q ^ 2) * (2 * P * M) := by
            calc (P * Q ^ 2) * (sigma M * (u' * u))
                = sigma M * (Q ^ 2 * u') * (P * u) := by ac_rfl
              _ = sigma M * sigmaPow P 2 * sigmaPow Q 2 := by rw [← hu', ← hu]
              _ = 2 * (M * (P ^ 2 * Q ^ 2)) := hsig_N
              _ = (P * Q ^ 2) * (2 * P * M) := by rw [Nat.pow_two P]; ac_rfl
          exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) h1
        have hP_nd_u' : ¬ P ∣ u' := fun h =>
          not_dvd_sigmaPow hP 2 (by rw [hu']; exact Nat.dvd_trans h (Nat.dvd_mul_left _ _))
        have hP_dvd_sigM : P ∣ sigma M := by
          have hcop_P : Nat.gcd P (u' * u) = 1 :=
            Nat.Coprime.mul_right (prime_coprime_of_not_dvd hP hP_nd_u') (prime_coprime_of_not_dvd hP hP_nd_u)
          exact Nat.Coprime.dvd_of_dvd_mul_right hcop_P ⟨2 * M, by rw [hcancel]; ac_rfl⟩
        have h2P_dvd : 2 * P ∣ sigma M :=
          Nat.Coprime.mul_dvd_of_dvd_of_dvd
            (Nat.Coprime.symm (prime_coprime_of_not_dvd hP (fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega)))
            h2_dvd_sigM hP_dvd_sigM
        rcases h2P_dvd with ⟨v, hv⟩
        have hv_pos : 1 ≤ v := by
          rcases Nat.eq_zero_or_pos v with rfl | h
          · have := sigma_pos hM; rw [hv] at this; simp at this
          · exact h
        have hM_eq : M = u * u' * v := by
          have h1 : (2 * P) * M = (2 * P) * (u * u' * v) := by
            calc (2 * P) * M = sigma M * (u' * u) := hcancel.symm
              _ = (2 * P * v) * (u' * u) := by rw [hv]
              _ = (2 * P) * (u * u' * v) := by ac_rfl
          exact Nat.eq_of_mul_eq_mul_left (by omega) h1
        have hP3Q2v : P ^ 3 * Q ^ 2 * v < N := by
          have hN_eq : N = P * sigmaPow Q 2 * sigmaPow P 2 * v := by
            calc N = M * (P ^ 2 * Q ^ 2) := hfac
              _ = (u * u' * v) * (P ^ 2 * Q ^ 2) := by rw [hM_eq]
              _ = P * (P * u) * (Q ^ 2 * u') * v := by rw [Nat.pow_two P]; ac_rfl
              _ = P * sigmaPow Q 2 * sigmaPow P 2 * v := by rw [← hu, ← hu']
          rw [hN_eq]
          have h1 : Q ^ 2 < sigmaPow Q 2 := sigmaPow_gt_pow (by decide)
          have h2 : P ^ 2 < sigmaPow P 2 := sigmaPow_gt_pow (by decide)
          calc P ^ 3 * Q ^ 2 * v = (P * v) * (Q ^ 2 * P ^ 2) := by
                rw [show 3 = 2 + 1 by decide, Nat.pow_succ]; ac_rfl
            _ < (P * v) * (sigmaPow Q 2 * sigmaPow P 2) :=
                Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h1 h2) (Nat.mul_pos (by omega) hv_pos)
            _ = P * sigmaPow Q 2 * sigmaPow P 2 * v := by ac_rfl
        have hvQ5 : v * Q ^ 5 < N := by
          have hQ5 : Q ^ 5 ≤ P ^ 3 * Q ^ 2 := by
            rw [show 5 = 3 + 2 by decide, Nat.pow_add]
            exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 3)
          calc v * Q ^ 5 ≤ v * (P ^ 3 * Q ^ 2) := Nat.mul_le_mul_left v hQ5
            _ = P ^ 3 * Q ^ 2 * v := by ac_rfl
            _ < N := hP3Q2v
        have hQv2 : Q < 96 * v ^ 2 := by
          have := one_factor_supply_gap (c := 2) (v := v) hperf hM hB_gt1 hQ3 hP (by omega) (by decide)
            hfac hcop_MB hB_rat hM_lt (by rw [hv]; ac_rfl)
          rw [Nat.mul_pow] at this
          have heq : 24 * (2 ^ 2 * v ^ 2) = 96 * v ^ 2 := by grind
          rw [heq] at this; exact this
        have hQ11 : Q ^ 11 < 96 * N ^ 2 := by
          have h2 := Nat.pow_lt_pow_left hvQ5 (by decide : 2 ≠ 0)
          rw [Nat.mul_pow, ← Nat.pow_mul] at h2
          have hmul : v ^ 2 * Q ^ 11 < v ^ 2 * (96 * N ^ 2) := by
            calc v ^ 2 * Q ^ 11 = Q * (v ^ 2 * Q ^ 10) := by
                  rw [Nat.pow_succ Q 10]; ac_rfl
              _ < (96 * v ^ 2) * N ^ 2 := Nat.mul_lt_mul_of_lt_of_lt hQv2 h2
              _ = v ^ 2 * (96 * N ^ 2) := by ac_rfl
          exact Nat.lt_of_mul_lt_mul_left hmul
        refine ⟨p2_of_pow11_lt_96N2 hperf.1 (by omega) hQ11, ?_⟩
        -- Top-two product: (PQ)^11 < 9216 * N^4 => (PQ)^25 < 5^25 * N^12
        have hPQ11 : (P * Q) ^ 11 < 9216 * N ^ 4 := by
          have h4 := Nat.pow_lt_pow_left hP3Q2v (by decide : 4 ≠ 0)
          have h2 := Nat.pow_lt_pow_left hQv2 (by decide : 2 ≠ 0)
          rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h4
          rw [Nat.mul_pow, ← Nat.pow_mul] at h2
          have hmul : (P * v ^ 4) * (P * Q) ^ 11 < (P * v ^ 4) * (9216 * N ^ 4) := by
            calc (P * v ^ 4) * (P * Q) ^ 11
                = (P ^ 12 * Q ^ 8 * v ^ 4) * Q ^ 2 * Q := by
                  rw [Nat.mul_pow]
                  have hP12 : P * P ^ 11 = P ^ 12 := by rw [Nat.mul_comm, ← Nat.pow_succ]
                  have hQ11' : Q ^ 11 = Q ^ 8 * Q ^ 2 * Q := by
                    rw [show 11 = 8 + 2 + 1 by decide, Nat.pow_succ, Nat.pow_add]
                  rw [hQ11']
                  calc P * v ^ 4 * (P ^ 11 * (Q ^ 8 * Q ^ 2 * Q))
                      = (P * P ^ 11) * Q ^ 8 * v ^ 4 * Q ^ 2 * Q := by ac_rfl
                    _ = P ^ 12 * Q ^ 8 * v ^ 4 * Q ^ 2 * Q := by rw [hP12]
              _ ≤ (P ^ 12 * Q ^ 8 * v ^ 4) * Q ^ 2 * P := Nat.mul_le_mul_left _ (by omega)
              _ < (N ^ 4 * (96 ^ 2 * v ^ 4)) * P :=
                  Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_lt_of_lt h4 h2) (by omega)
              _ = (P * v ^ 4) * (9216 * N ^ 4) := by
                  have : 96 ^ 2 = 9216 := by decide
                  rw [this]; ac_rfl
          exact Nat.lt_of_mul_lt_mul_left hmul
        have hpow11 : ((P * Q) ^ 25) ^ 11 < (5 ^ 25 * N ^ 12) ^ 11 := by
          have h25 := Nat.pow_lt_pow_left hPQ11 (by decide : 25 ≠ 0)
          rw [Nat.mul_pow 9216, ← Nat.pow_mul N] at h25
          have hNpow : N ^ (4 * 25) ≤ N ^ (12 * 11) := Nat.pow_le_pow_right hperf.1 (by decide)
          have hcoeff : 9216 ^ 25 ≤ (5 ^ 25) ^ 11 := by
            have hbase : 9216 ≤ 5 ^ 11 := by decide
            calc 9216 ^ 25 ≤ (5 ^ 11) ^ 25 := Nat.pow_le_pow_left hbase 25
              _ = (5 ^ 25) ^ 11 := hpow_comm 5 11 25
          calc ((P * Q) ^ 25) ^ 11 = ((P * Q) ^ 11) ^ 25 := hpow_comm (P * Q) 25 11
            _ < 9216 ^ 25 * N ^ (4 * 25) := h25
            _ ≤ (5 ^ 25) ^ 11 * N ^ (12 * 11) := Nat.mul_le_mul hcoeff hNpow
            _ = (5 ^ 25 * N ^ 12) ^ 11 := by rw [Nat.mul_pow, ← Nat.pow_mul N 12 11]
        rcases Nat.lt_or_ge ((P * Q) ^ 25) (5 ^ 25 * N ^ 12) with hlt | hge
        · exact hlt
        · exfalso; have := Nat.pow_le_pow_left hge 11; omega
      · -- Subcase 3c(i): Q ∥ sigmaPow P 2 => 2 * P * Q ∣ sigma M => Q^6 < 2*N!
        rcases hQ_dvd with ⟨u', hu'⟩
        have hu'_pos : 1 ≤ u' := by
          rcases Nat.eq_zero_or_pos u' with rfl | h
          · have := sigmaPow_pos P 2; rw [hu'] at this; simp at this
          · exact h
        have hQ_nd_u' : ¬ Q ∣ u' := fun ⟨k, hk⟩ => hQ2_dvd ⟨k, by rw [hu', hk, Nat.pow_two]; ac_rfl⟩
        have hP_nd_u' : ¬ P ∣ u' := fun h =>
          not_dvd_sigmaPow hP 2 (by rw [hu']; exact Nat.dvd_trans h (Nat.dvd_mul_left _ _))
        have hQ_nd_u : ¬ Q ∣ u := fun h =>
          not_dvd_sigmaPow hQ 2 (by rw [hu]; exact Nat.dvd_trans h (Nat.dvd_mul_left _ _))
        have hcancel : sigma M * (u' * u) = 2 * P * Q * M := by
          have h1 : (P * Q) * (sigma M * (u' * u)) = (P * Q) * (2 * P * Q * M) := by
            calc (P * Q) * (sigma M * (u' * u))
                = sigma M * (Q * u') * (P * u) := by ac_rfl
              _ = sigma M * sigmaPow P 2 * sigmaPow Q 2 := by rw [← hu', ← hu]
              _ = 2 * (M * (P ^ 2 * Q ^ 2)) := hsig_N
              _ = (P * Q) * (2 * P * Q * M) := by rw [Nat.pow_two P, Nat.pow_two Q]; ac_rfl
          exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by omega) (by omega)) h1
        have hPQ_dvd : P * Q ∣ sigma M := by
          have hcop_PQ' : Nat.gcd (P * Q) (u' * u) = 1 :=
            Nat.Coprime.mul_left
              (Nat.Coprime.mul_right (prime_coprime_of_not_dvd hP hP_nd_u') (prime_coprime_of_not_dvd hP hP_nd_u))
              (Nat.Coprime.mul_right (prime_coprime_of_not_dvd hQ hQ_nd_u') (prime_coprime_of_not_dvd hQ hQ_nd_u))
          exact Nat.Coprime.dvd_of_dvd_mul_right hcop_PQ' ⟨2 * M, by rw [hcancel]; ac_rfl⟩
        have h2PQ_dvd : 2 * (P * Q) ∣ sigma M :=
          Nat.Coprime.mul_dvd_of_dvd_of_dvd
            (Nat.Coprime.symm (Nat.Coprime.mul_left
              (prime_coprime_of_not_dvd hP (fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega))
              (prime_coprime_of_not_dvd hQ (fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega))))
            h2_dvd_sigM hPQ_dvd
        rcases h2PQ_dvd with ⟨v, hv⟩
        have hv_pos : 1 ≤ v := by
          rcases Nat.eq_zero_or_pos v with rfl | h
          · have := sigma_pos hM; rw [hv] at this; simp at this
          · exact h
        have hM_eq : M = u * u' * v := by
          have h1 : (2 * P * Q) * M = (2 * P * Q) * (u * u' * v) := by
            calc (2 * P * Q) * M = sigma M * (u' * u) := hcancel.symm
              _ = (2 * (P * Q) * v) * (u' * u) := by rw [hv]
              _ = (2 * P * Q) * (u * u' * v) := by ac_rfl
          exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by omega) (by omega)) h1
        have hQ6 : Q ^ 6 < 2 * N := by
          have hN_eq : N = P * Q * sigmaPow Q 2 * sigmaPow P 2 * v := by
            calc N = M * (P ^ 2 * Q ^ 2) := hfac
              _ = (u * u' * v) * (P ^ 2 * Q ^ 2) := by rw [hM_eq]
              _ = P * Q * (P * u) * (Q * u') * v := by rw [Nat.pow_two P, Nat.pow_two Q]; ac_rfl
              _ = P * Q * sigmaPow Q 2 * sigmaPow P 2 * v := by rw [← hu, ← hu']
          have h1 : Q ^ 2 < sigmaPow Q 2 := sigmaPow_gt_pow (by decide)
          have h2 : Q ^ 2 < sigmaPow P 2 :=
            Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) 2) (sigmaPow_gt_pow (by decide))
          have hN_gt : Q ^ 6 < N := by
            rw [hN_eq]
            calc Q ^ 6 = (Q * Q) * (Q ^ 2 * Q ^ 2) * 1 := by
                  rw [show 6 = 1 + 1 + 2 + 2 by decide, Nat.pow_add, Nat.pow_add, Nat.pow_add, Nat.pow_one]; ac_rfl
              _ < (P * Q) * (sigmaPow Q 2 * sigmaPow P 2) * v := by
                  have hPQ_gt : Q * Q < P * Q := Nat.mul_lt_mul_of_pos_right hQP (by omega)
                  have hs_gt : Q ^ 2 * Q ^ 2 < sigmaPow Q 2 * sigmaPow P 2 := Nat.mul_lt_mul_of_lt_of_lt h1 h2
                  exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt hPQ_gt hs_gt) hv_pos (by omega)
              _ = P * Q * sigmaPow Q 2 * sigmaPow P 2 * v := by ac_rfl
          omega
        exact hfrom_Q6 hQ6
    · -- Subcase 3b: Q ∤ sigmaPow P 2 => sigmaPow P 2 ∣ M => Q^6 < 2*N!
      have hdvd_M : sigmaPow P 2 ∣ M := by
        have h1 : sigmaPow P 2 ∣ M * (2 * P ^ 2 * Q ^ 2) :=
          ⟨sigma M * sigmaPow Q 2, by
            calc M * (2 * P ^ 2 * Q ^ 2) = 2 * (M * (P ^ 2 * Q ^ 2)) := by ac_rfl
              _ = sigma M * sigmaPow P 2 * sigmaPow Q 2 := hsig_N.symm
              _ = sigmaPow P 2 * (sigma M * sigmaPow Q 2) := by ac_rfl⟩
        have hodd_P := sigmaPow_even_odd hP_odd 1
        simp only [Nat.mul_one] at hodd_P
        have hcop_2 : Nat.gcd (sigmaPow P 2) 2 = 1 :=
          Nat.Coprime.symm (prime_coprime_of_not_dvd ⟨by decide, fun d hd => by
            have hd_pos : 0 < d := by rcases Nat.eq_zero_or_pos d with rfl | h0; (· simp at hd); exact h0
            have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega⟩ (fun h => by
              have := Nat.mod_eq_zero_of_dvd h; omega))
        have hcop_P2 : Nat.gcd (sigmaPow P 2) (P ^ 2) = 1 :=
          Nat.Coprime.symm (coprime_prime_pow_sigmaPow hP 2)
        have hcop_Q2 : Nat.gcd (sigmaPow P 2) (Q ^ 2) = 1 :=
          Nat.Coprime.pow_right 2 (Nat.Coprime.symm (prime_coprime_of_not_dvd hQ hQ_dvd))
        have hcop : Nat.gcd (sigmaPow P 2) (2 * P ^ 2 * Q ^ 2) = 1 :=
          Nat.Coprime.mul_right (Nat.Coprime.mul_right hcop_2 hcop_P2) hcop_Q2
        exact Nat.Coprime.dvd_of_dvd_mul_right hcop h1
      have hM_ge : P ^ 2 < M := Nat.lt_of_lt_of_le (sigmaPow_gt_pow (by decide)) (Nat.le_of_dvd hM hdvd_M)
      have hQ6 : Q ^ 6 < 2 * N := by
        have hN_gt : Q ^ 6 < N := by
          rw [hfac]
          calc Q ^ 6 = Q ^ 2 * (Q ^ 2 * Q ^ 2) := by rw [← Nat.pow_add, ← Nat.pow_add]
            _ ≤ P ^ 2 * (P ^ 2 * Q ^ 2) :=
                Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2)
                  (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2))
            _ < M * (P ^ 2 * Q ^ 2) := Nat.mul_lt_mul_of_pos_right hM_ge (by omega)
        omega
      exact hfrom_Q6 hQ6
  · -- Subcase 3a: P ∤ sigmaPow Q 2 => sigmaPow Q 2 ∣ M => Q^6 < 2*N!
    have hdvd_M : sigmaPow Q 2 ∣ M := by
      have h1 : sigmaPow Q 2 ∣ M * (2 * P ^ 2 * Q ^ 2) :=
        ⟨sigma M * sigmaPow P 2, by
          calc M * (2 * P ^ 2 * Q ^ 2) = 2 * (M * (P ^ 2 * Q ^ 2)) := by ac_rfl
            _ = sigma M * sigmaPow P 2 * sigmaPow Q 2 := hsig_N.symm
            _ = sigmaPow Q 2 * (sigma M * sigmaPow P 2) := by ac_rfl⟩
      have hodd_Q := sigmaPow_even_odd hQ_odd 1
      simp only [Nat.mul_one] at hodd_Q
      have hcop_2 : Nat.gcd (sigmaPow Q 2) 2 = 1 :=
        Nat.Coprime.symm (prime_coprime_of_not_dvd ⟨by decide, fun d hd => by
          have hd_pos : 0 < d := by rcases Nat.eq_zero_or_pos d with rfl | h0; (· simp at hd); exact h0
          have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega⟩ (fun h => by
            have := Nat.mod_eq_zero_of_dvd h; omega))
      have hcop_P2 : Nat.gcd (sigmaPow Q 2) (P ^ 2) = 1 :=
        Nat.Coprime.pow_right 2 (Nat.Coprime.symm (prime_coprime_of_not_dvd hP hP_dvd))
      have hcop_Q2 : Nat.gcd (sigmaPow Q 2) (Q ^ 2) = 1 :=
        Nat.Coprime.symm (coprime_prime_pow_sigmaPow hQ 2)
      have hcop : Nat.gcd (sigmaPow Q 2) (2 * P ^ 2 * Q ^ 2) = 1 :=
        Nat.Coprime.mul_right (Nat.Coprime.mul_right hcop_2 hcop_P2) hcop_Q2
      exact Nat.Coprime.dvd_of_dvd_mul_right hcop h1
    have hM_ge : Q ^ 2 < M := Nat.lt_of_lt_of_le (sigmaPow_gt_pow (by decide)) (Nat.le_of_dvd hM hdvd_M)
    have hQ6 : Q ^ 6 < 2 * N := by
      have hN_gt : Q ^ 6 < N := by
        rw [hfac]
        calc Q ^ 6 = Q ^ 2 * (Q ^ 2 * Q ^ 2) := by rw [← Nat.pow_add, ← Nat.pow_add]
          _ ≤ Q ^ 2 * (P ^ 2 * Q ^ 2) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2))
          _ < M * (P ^ 2 * Q ^ 2) := Nat.mul_lt_mul_of_pos_right hM_ge (by omega)
      omega
    exact hfrom_Q6 hQ6

/-! =========================================================================
    SECTION 5: UNIFIED THEOREMS 1 & 2 (ALL EXPONENT CONFIGURATIONS)
    ========================================================================= -/

/-- Master Unconditional Theorem 1 & Theorem 2:
    Let `N = M * (Q^aQ * P^aP)` be an odd perfect number with two largest prime factors
    `3 ≤ Q < P`, every prime dividing `M` strictly `< Q`, Euler exponent structure on `(aQ, aP)`
    (at most one is odd `≡ 1 (mod 4)`, the rest are positive even), and `P^3 < 3 * N`
    (Lemma 1.2). Then unconditionally:
      - Theorem 1: `Q^21 < 24576 * N^4`       (i.e. `Q < 1.62 * N^(4/21)`)
      - Theorem 2: `(P * Q)^25 < 5^25 * N^12` (i.e. `P * Q < 5 * N^(12/25)`). -/
theorem second_largest_and_product_bounds {N Q P aQ aP M : Nat}
    (hperf : IsOddPerfect N)
    (hQ : IsPrime Q) (hQ3 : 3 ≤ Q) (hP : IsPrime P) (hQP : Q < P) (hM : 0 < M)
    (hfac : N = M * (Q ^ aQ * P ^ aP))
    (hcop_MQ : Nat.gcd M (Q ^ aQ) = 1) (hcop_MP : Nat.gcd M (P ^ aP) = 1)
    (hM_lt : ∀ r, IsPrime r → r ∣ M → r < Q)
    (heuler : (aQ % 4 = 1 ∧ 2 ≤ aP ∧ aP % 2 = 0) ∨
              (aP % 4 = 1 ∧ 2 ≤ aQ ∧ aQ % 2 = 0) ∨
              (2 ≤ aQ ∧ aQ % 2 = 0 ∧ 2 ≤ aP ∧ aP % 2 = 0))
    (hP3_3N : P ^ 3 < 3 * N) :
    Q ^ 21 < 24576 * N ^ 4 ∧ (P * Q) ^ 25 < 5 ^ 25 * N ^ 12 := by
  have hP3 : 3 ≤ P := by omega
  have hcop_QP : Nat.gcd (Q ^ aQ) (P ^ aP) = 1 :=
    Nat.Coprime.pow_left aQ (Nat.Coprime.pow_right aP (prime_coprime_of_ne hQ hP (by omega)))
  have hpow_comm : ∀ (a m n : Nat), (a ^ m) ^ n = (a ^ n) ^ m := fun a m n => by
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
  -- Helper: from Q^8 < 2*N (and P^3 < 3*N), get BOTH bounds!
  have hfrom_Q8 : Q ^ 8 < 2 * N → Q ^ 21 < 24576 * N ^ 4 ∧ (P * Q) ^ 25 < 5 ^ 25 * N ^ 12 := by
    intro hQ8
    refine ⟨?_, ?_⟩
    · have h3 := Nat.pow_lt_pow_left hQ8 (by decide : 3 ≠ 0)
      rw [← Nat.pow_mul, Nat.mul_pow] at h3
      have hQle : Q ^ 21 ≤ Q ^ 24 := Nat.pow_le_pow_right (by omega) (by decide)
      have hNle : N ^ 3 ≤ N ^ 4 := Nat.pow_le_pow_right hperf.1 (by decide)
      calc Q ^ 21 ≤ Q ^ 24 := hQle
        _ < 2 ^ 3 * N ^ 3 := h3
        _ ≤ 8 * N ^ 4 := Nat.mul_le_mul_left 8 hNle
        _ < 24576 * N ^ 4 := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos hperf.1)
    · have hPQ24 : (P * Q) ^ 24 < 52488 * N ^ 11 := by
        have h8 := Nat.pow_lt_pow_left hP3_3N (by decide : 8 ≠ 0)
        have h3 := Nat.pow_lt_pow_left hQ8 (by decide : 3 ≠ 0)
        rw [← Nat.pow_mul, Nat.mul_pow] at h8 h3
        calc (P * Q) ^ 24 = P ^ 24 * Q ^ 24 := Nat.mul_pow P Q 24
          _ < (3 ^ 8 * N ^ 8) * (2 ^ 3 * N ^ 3) := Nat.mul_lt_mul_of_lt_of_lt h8 h3
          _ = 52488 * N ^ 11 := by
              have h52 : 3 ^ 8 * 2 ^ 3 = 52488 := by decide
              rw [show (11 : Nat) = 8 + 3 by decide, Nat.pow_add, ← h52]; ac_rfl
      have hpow24 : ((P * Q) ^ 25) ^ 24 < (5 ^ 25 * N ^ 12) ^ 24 := by
        have h25 := Nat.pow_lt_pow_left hPQ24 (by decide : 25 ≠ 0)
        rw [Nat.mul_pow 52488] at h25
        have hpow_le : ∀ (a b c d : Nat), a * b ≤ c * d → (N ^ a) ^ b ≤ (N ^ c) ^ d := by
          intro a b c d hab; rw [← Nat.pow_mul, ← Nat.pow_mul]; exact Nat.pow_le_pow_right hperf.1 hab
        have hNpow : (N ^ 11) ^ 25 ≤ (N ^ 12) ^ 24 := hpow_le 11 25 12 24 (by decide)
        have hcoeff : 52488 ^ 25 ≤ (5 ^ 25) ^ 24 := by
          have hbase : 52488 ≤ 5 ^ 24 := by decide
          calc 52488 ^ 25 ≤ (5 ^ 24) ^ 25 := Nat.pow_le_pow_left hbase 25
            _ = (5 ^ 25) ^ 24 := hpow_comm 5 24 25
        calc ((P * Q) ^ 25) ^ 24 = ((P * Q) ^ 24) ^ 25 := hpow_comm (P * Q) 25 24
          _ < 52488 ^ 25 * (N ^ 11) ^ 25 := h25
          _ ≤ (5 ^ 25) ^ 24 * (N ^ 12) ^ 24 := Nat.mul_le_mul hcoeff hNpow
          _ = (5 ^ 25 * N ^ 12) ^ 24 := by rw [Nat.mul_pow]
      rcases Nat.lt_or_ge ((P * Q) ^ 25) (5 ^ 25 * N ^ 12) with hlt | hge
      · exact hlt
      · exfalso; have := Nat.pow_le_pow_left hge 24; omega
  -- Helper: if `aP ≥ 4`, then `P^8 < 2*N` (and hence `Q^8 < 2*N`)!
  have hQ8_of_aP4 : 4 ≤ aP → Q ^ 8 < 2 * N := by
    intro haP4
    have hdiv : P ^ aP * sigmaPow P aP ∣ 2 * N := by
      have hcop := coprime_prime_pow_sigmaPow hP aP
      have hd1 : P ^ aP ∣ 2 * N := ⟨2 * M * Q ^ aQ, by rw [hfac]; ac_rfl⟩
      have hd2 : sigmaPow P aP ∣ 2 * N := by
        have hsig_N : sigma N = sigma (M * Q ^ aQ) * sigma (P ^ aP) := by
          have hfac' : N = (M * Q ^ aQ) * P ^ aP := by rw [hfac]; ac_rfl
          rw [hfac']; exact sigma_mul_coprime (Nat.mul_pos hM (Nat.pow_pos (by omega)))
            (Nat.pow_pos (by omega)) (Nat.Coprime.mul_left hcop_MP hcop_QP)
        rw [sigma_prime_pow hP aP, hperf.2.2] at hsig_N
        exact ⟨sigma (M * Q ^ aQ), by rw [hsig_N, Nat.mul_comm]⟩
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hd1 hd2
    have hle := Nat.le_of_dvd (by have := hperf.1; omega) hdiv
    have hP4 : P ^ 4 ≤ P ^ aP := Nat.pow_le_pow_right (by omega) haP4
    have hgt : P ^ 8 < P ^ aP * sigmaPow P aP := by
      calc P ^ 8 = P ^ 4 * P ^ 4 := by rw [← Nat.pow_add]
        _ ≤ P ^ aP * P ^ aP := Nat.mul_le_mul hP4 hP4
        _ < P ^ aP * sigmaPow P aP := Nat.mul_lt_mul_of_pos_left (sigmaPow_gt_pow (by omega)) (Nat.pow_pos (by omega))
    have hQ8P8 : Q ^ 8 < P ^ 8 := Nat.pow_lt_pow_left hQP (by decide)
    omega
  -- Helper: if `aQ ≥ 4`, then `Q^8 < 2*N`!
  have hQ8_of_aQ4 : 4 ≤ aQ → Q ^ 8 < 2 * N := by
    intro haQ4
    have hdiv : Q ^ aQ * sigmaPow Q aQ ∣ 2 * N := by
      have hcop := coprime_prime_pow_sigmaPow hQ aQ
      have hd1 : Q ^ aQ ∣ 2 * N := ⟨2 * M * P ^ aP, by rw [hfac]; ac_rfl⟩
      have hd2 : sigmaPow Q aQ ∣ 2 * N := by
        have hsig_N : sigma N = sigma (M * P ^ aP) * sigma (Q ^ aQ) := by
          have hfac' : N = (M * P ^ aP) * Q ^ aQ := by rw [hfac]; ac_rfl
          rw [hfac']; exact sigma_mul_coprime (Nat.mul_pos hM (Nat.pow_pos (by omega)))
            (Nat.pow_pos (by omega)) (Nat.Coprime.mul_left hcop_MQ (Nat.Coprime.symm hcop_QP))
        rw [sigma_prime_pow hQ aQ, hperf.2.2] at hsig_N
        exact ⟨sigma (M * P ^ aP), by rw [hsig_N, Nat.mul_comm]⟩
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hd1 hd2
    have hle := Nat.le_of_dvd (by have := hperf.1; omega) hdiv
    have hQ4 : Q ^ 4 ≤ Q ^ aQ := Nat.pow_le_pow_right (by omega) haQ4
    have hgt : Q ^ 8 < Q ^ aQ * sigmaPow Q aQ := by
      calc Q ^ 8 = Q ^ 4 * Q ^ 4 := by rw [← Nat.pow_add]
        _ ≤ Q ^ aQ * Q ^ aQ := Nat.mul_le_mul hQ4 hQ4
        _ < Q ^ aQ * sigmaPow Q aQ := Nat.mul_lt_mul_of_pos_left (sigmaPow_gt_pow (by omega)) (Nat.pow_pos (by omega))
    omega
  rcases heuler with ⟨haQ1, haP2, haP_ev⟩ | ⟨haP1, haQ2, haQ_ev⟩ | ⟨haQ2, haQ_ev, haP2, haP_ev⟩
  · -- Case 1: Q is special (aQ ≡ 1 mod 4), P is nonspecial (aP ≥ 2 even)
    by_cases haP4 : 4 ≤ aP
    · exact hfrom_Q8 (hQ8_of_aP4 haP4)
    · have haP_eq2 : aP = 2 := by omega
      subst haP_eq2
      by_cases haQ5 : 5 ≤ aQ
      · exact hfrom_Q8 (hQ8_of_aQ4 (by omega))
      · have haQ_eq1 : aQ = 1 := by omega
        subst haQ_eq1
        simp only [Nat.pow_one] at hfac hcop_MQ
        exact case1_bounds hperf hQ hQ3 hP hQP hM hfac hcop_MQ hcop_MP hM_lt
  · -- Case 2: P is special (aP ≡ 1 mod 4), Q is nonspecial (aQ ≥ 2 even)
    by_cases haQ4 : 4 ≤ aQ
    · exact hfrom_Q8 (hQ8_of_aQ4 haQ4)
    · have haQ_eq2 : aQ = 2 := by omega
      subst haQ_eq2
      by_cases haP5 : 5 ≤ aP
      · exact hfrom_Q8 (hQ8_of_aP4 (by omega))
      · have haP_eq1 : aP = 1 := by omega
        subst haP_eq1
        simp only [Nat.pow_one] at hfac hcop_MP
        exact case2_bounds hperf hQ hQ3 hP hQP hM (by rw [hfac, Nat.mul_comm (Q ^ 2)]) hcop_MP hcop_MQ hM_lt hP3_3N
  · -- Case 3: Neither P nor Q is special (aQ, aP ≥ 2 even)
    by_cases haQ4 : 4 ≤ aQ
    · exact hfrom_Q8 (hQ8_of_aQ4 haQ4)
    · by_cases haP4 : 4 ≤ aP
      · exact hfrom_Q8 (hQ8_of_aP4 haP4)
      · have haQ_eq2 : aQ = 2 := by omega
        have haP_eq2 : aP = 2 := by omega
        subst haQ_eq2; subst haP_eq2
        exact case3_bounds hperf hQ hQ3 hP hQP hM (by rw [hfac, Nat.mul_comm (Q ^ 2)]) hcop_MP hcop_MQ hM_lt

/-! =========================================================================
    SECTION 6: THEOREM 3 (ALL j-TH LARGEST PRIME FACTORS, j ≥ 3)
    ========================================================================= -/

/-- Helper: splitting a positive integer `m` into its `S`-part `D` (all prime factors dividing `S`)
    and its `S`-free part `v` (`gcd v S = 1`), with `m = v * D`.
    Moreover, if every prime dividing `S` is `≥ R`, then either:
    - `D = 1`, OR
    - `D` is a single prime `P_* ≥ R` with `P_* ∣ S`, OR
    - `R^2 ≤ D`. -/
theorem split_S_part {m S R : Nat} (hm : 0 < m) (_hS : 0 < S)
    (hS_ge : ∀ p, IsPrime p → p ∣ S → R ≤ p) :
    ∃ v D, 0 < v ∧ 0 < D ∧ m = v * D ∧ Nat.gcd v S = 1 ∧
      (D = 1 ∨ (IsPrime D ∧ D ∣ S ∧ R ≤ D) ∨ R ^ 2 ≤ D) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hcop : Nat.gcd m S = 1
    · exact ⟨m, 1, hm, by decide, (Nat.mul_one m).symm, hcop, Or.inl rfl⟩
    · have hg_pos : 0 < Nat.gcd m S := Nat.gcd_pos_of_pos_left S hm
      have hg_ge2 : 2 ≤ Nat.gcd m S := by omega
      rcases exists_prime_dvd hg_ge2 with ⟨p, hp, hpg⟩
      have hpm : p ∣ m := Nat.dvd_trans hpg (Nat.gcd_dvd_left m S)
      have hpS : p ∣ S := Nat.dvd_trans hpg (Nat.gcd_dvd_right m S)
      have hpR : R ≤ p := hS_ge p hp hpS
      rcases hpm with ⟨k, hk⟩
      have hk_pos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | h0; (· simp at hk; omega); exact h0
      have hk_lt : k < m := by
        have hp2 : 2 ≤ p := hp.1
        calc k = 1 * k := (Nat.one_mul k).symm
          _ < p * k := Nat.mul_lt_mul_of_pos_right (by omega) hk_pos
          _ = m := hk.symm
      rcases ih k hk_lt hk_pos with ⟨v, D', hv, hD', hk_eq, hcop_v, hD'_cases⟩
      refine ⟨v, p * D', hv, Nat.mul_pos (by have := hp.1; omega) hD',
        by rw [hk, hk_eq]; ac_rfl, hcop_v, ?_⟩
      rcases hD'_cases with rfl | ⟨hD'p, _, hD'R⟩ | hD'R2
      · right; left; rw [Nat.mul_one]; exact ⟨hp, hpS, hpR⟩
      · right; right
        rw [Nat.pow_two]; exact Nat.mul_le_mul hpR hD'R
      · right; right
        calc R ^ 2 ≤ D' := hD'R2
          _ = 1 * D' := (Nat.one_mul D').symm
          _ ≤ p * D' := Nat.mul_le_mul_right D' (by have := hp.1; omega)

/-- Theorem 3 (Uniform Bound on the j-th Largest Prime Factor for ALL `j ≥ 3`):
    Let `N = S * M` be an odd perfect number with `gcd S M = 1`, `M > 1`, where `S` is the
    product of the `j ≥ 3` largest prime-power components (all primes `≥ R ≥ 3`, every prime
    dividing `M` strictly `< R`, ratio bound `sigma S * (R - 1)^j < S * R^j`).
    Suppose the total exponent sum `E` of `S` satisfies either:
    - Case A: `R^(2*j + 1) < S` (exponent sum `≥ 2*j + 1`), OR
    - Case B: `R^(2*j) < S` (exponent sum `= 2*j`), OR
    - Case C: `R^(2*j - 1) < S` (exponent sum `= 2*j - 1`).
    Then unconditionally:
      `R^(4*j + 1) < 16 * j * (j + 1) * N^2`  (and `R^(4*j + 1) < 2^(4*j + 1) * N^2`). -/
theorem jth_largest_prime_bound {N S M R j : Nat}
    (hperf : IsOddPerfect N)
    (hj : 3 ≤ j) (hR3 : 3 ≤ R) (hM : 1 < M) (hS : 1 < S)
    (hfac : N = M * S) (hcop_MS : Nat.gcd M S = 1)
    (hS_ge : ∀ p, IsPrime p → p ∣ S → R ≤ p)
    (hM_lt : ∀ r, IsPrime r → r ∣ M → r < R)
    (hS_rat : sigma S * (R - 1) ^ j < S * R ^ j)
    (hS_lb : R ^ (2 * j + 1) ≤ S ∨ R ^ (2 * j) ≤ S ∨ R ^ (2 * j - 1) ≤ S) :
    R ^ (4 * j + 1) < 16 * j * (j + 1) * N ^ 2 := by
  have hM_pos : 0 < M := by omega
  have hS_pos : 0 < S := by omega
  have hR_pos : 0 < R := by omega
  have hsig_N : sigma M * sigma S = 2 * (M * S) := by
    rw [← sigma_mul_coprime hM_pos hS_pos hcop_MS, ← hfac]; exact hperf.2.2
  -- Helper: from `R^(2*j + 1) < c * N` with `c^2 ≤ 16 * j * (j + 1)`, get target!
  have hfrom_2j1 : ∀ c, R ^ (2 * j + 1) < c * N → c ^ 2 ≤ 16 * j * (j + 1) →
      R ^ (4 * j + 1) < 16 * j * (j + 1) * N ^ 2 := by
    intro c hlt hc
    have h2 := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
    rw [← Nat.pow_mul, Nat.mul_pow] at h2
    have h4j : (2 * j + 1) * 2 = 4 * j + 2 := by omega
    rw [h4j] at h2
    have hRle : R ^ (4 * j + 1) ≤ R ^ (4 * j + 2) := Nat.pow_le_pow_right hR_pos (by omega)
    calc R ^ (4 * j + 1) ≤ R ^ (4 * j + 2) := hRle
      _ < c ^ 2 * N ^ 2 := h2
      _ ≤ 16 * j * (j + 1) * N ^ 2 := Nat.mul_le_mul_right _ hc
  rcases hS_lb with hA | hB | hC
  · -- Case A: R^(2*j + 1) ≤ S < M * S = N
    have hlt : R ^ (2 * j + 1) < 1 * N := by
      rw [Nat.one_mul, hfac]
      calc R ^ (2 * j + 1) ≤ S := hA
        _ = 1 * S := (Nat.one_mul S).symm
        _ < M * S := Nat.mul_lt_mul_of_pos_right hM hS_pos
    exact hfrom_2j1 1 hlt (by have := Nat.mul_pos (by omega : 0 < 16 * j) (by omega : 0 < j + 1); omega)
  · -- Case B: R^(2*j) ≤ S, Step-0 gap gives R < 2 * j * M => R^(2*j + 1) < 2 * j * N
    have hR_lt : R < 2 * j * M :=
      abundancy_gap_step0 hperf hM_pos hS (by omega) (by omega) hfac hcop_MS hS_rat
    have hlt : R ^ (2 * j + 1) < (2 * j) * N := by
      rw [Nat.pow_succ, hfac]
      calc R ^ (2 * j) * R < S * (2 * j * M) :=
            Nat.mul_lt_mul_of_le_of_lt hB hR_lt (by omega)
        _ = (2 * j) * (M * S) := by ac_rfl
    have hc : (2 * j) ^ 2 ≤ 16 * j * (j + 1) := by rw [Nat.pow_two]; grind
    exact hfrom_2j1 (2 * j) hlt hc
  · -- Case C: R^(2*j - 1) ≤ S; split sigma M = v * D with gcd(v, S) = 1
    rcases split_S_part (sigma_pos hM_pos) hS_pos hS_ge with ⟨v, D, hv_pos, hD_pos, hsig_M, hcop_vS, hD_cases⟩
    have hsigM_lt_2M : sigma M < 2 * M := proper_divisor_deficient hperf hM_pos hS hfac hcop_MS
    have hsigS_lt_2S : sigma S < 2 * S :=
      proper_divisor_deficient hperf hS_pos hM (by rw [hfac, Nat.mul_comm]) (Nat.Coprime.symm hcop_MS)
    rcases hD_cases with rfl | ⟨hDp, hDS, hDR⟩ | hDR2
    · -- D = 1 is impossible: then gcd(sigma M, S) = 1, so S ∣ sigma S, Wait: 2*S*M = sigma S * sigma M =>
      -- actually S ∣ sigma S * v with gcd(S, v) = 1 => S ∣ sigma S, wait: if 2 ∣ sigma S then S ∣ (sigma S / 2) =>
      -- sigma S ≥ 2 * S, contradicting sigma S < 2 * S! Wait: what if 2 ∤ sigma S?
      -- Even simpler: S is odd (since S ∣ N and N is odd), so gcd(S, 2) = 1, wait:
      -- S ∣ 2 * M * S = sigma M * sigma S = v * sigma S, and gcd(S, v) = 1 => S ∣ sigma S!
      -- Wait: if S ∣ sigma S and sigma S < 2 * S, then sigma S = S, contradicting S < sigma S (sigma_gt_self)!
      exfalso
      rw [Nat.mul_one] at hsig_M
      have hS_dvd_sigS : S ∣ sigma S := by
        have h1 : S ∣ v * sigma S := ⟨2 * M, by rw [← hsig_M, hsig_N]; ac_rfl⟩
        exact Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.symm hcop_vS) h1
      rcases hS_dvd_sigS with ⟨k, hk⟩
      have hS_lt := sigma_gt_self hS
      have hk_ge2 : 2 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | h0; (· simp at hk; omega)
        by_cases hk1 : k = 1; (· subst hk1; simp at hk; omega); omega
      have h2S_le : 2 * S ≤ sigma S := by
        rw [hk]; calc 2 * S = S * 2 := by ac_rfl
          _ ≤ S * k := Nat.mul_le_mul_left S hk_ge2
      omega
    · -- Subcase C2: D = P_* is a single prime ≥ R with sigma M = v * P_*!
      -- Extract the single component r₁^e₁ ∥ M with P_* ∣ sigmaPow r₁ e₁:
      have hdvd_P : D ∣ sigma M := ⟨v, by rw [hsig_M, Nat.mul_comm]⟩
      rcases component_extract_prime hDp hM_pos hdvd_P with ⟨r₁, e₁, M₀, hr₁, he₁, hM₀, hMM₀, hcop_M₀r₁, _, hD_r₁⟩
      have hr₁_dvd_M : r₁ ∣ M := by
        rw [hMM₀]
        exact Nat.dvd_trans ⟨r₁ ^ (e₁ - 1), by rw [Nat.mul_comm, ← Nat.pow_succ]; exact congrArg (r₁ ^ ·) (by omega)⟩
          (Nat.dvd_mul_left _ _)
      have hr₁_lt : r₁ < R := hM_lt r₁ hr₁ hr₁_dvd_M
      have hr₁_odd : r₁ % 2 = 1 := by
        have hdN : r₁ ∣ N := Nat.dvd_trans hr₁_dvd_M ⟨S, hfac⟩
        rcases hdN with ⟨k, hk⟩; by_cases h : r₁ % 2 = 1; (· exact h)
        exfalso; have h0 : r₁ % 2 = 0 := by omega
        have : N % 2 = 0 := by rw [hk, Nat.mul_mod, h0, Nat.zero_mul]
        have := hperf.2.1; omega
      have hr₁3 : 3 ≤ r₁ := odd_prime_ge_three hr₁ hr₁_odd
      have hM₀_le_v : M₀ ≤ v := by
        have hsig_split : sigma M₀ * sigmaPow r₁ e₁ = v * D := by
          rw [← hsig_M, hMM₀, sigma_mul_coprime hM₀ (Nat.pow_pos (by omega)) hcop_M₀r₁, sigma_prime_pow hr₁ e₁]
        rcases hD_r₁ with ⟨k, hk⟩
        rw [hk] at hsig_split
        have hd_v : sigma M₀ ∣ v := by
          have h1 : D * (sigma M₀ * k) = D * v := by
            calc D * (sigma M₀ * k) = sigma M₀ * (D * k) := by ac_rfl
              _ = v * D := hsig_split
              _ = D * v := by ac_rfl
          exact ⟨k, (Nat.mul_left_cancel hD_pos h1).symm⟩
        exact Nat.le_trans (sigma_ge_self hM₀) (Nat.le_of_dvd hv_pos hd_v)
      have hcop_M₀S : Nat.gcd M₀ S = 1 := (Nat.coprime_mul_iff_left.mp (hMM₀ ▸ hcop_MS)).1
      have hcop_r1S : Nat.gcd (r₁ ^ e₁) S = 1 := (Nat.coprime_mul_iff_left.mp (hMM₀ ▸ hcop_MS)).2
      have hstep := abundancy_gap_step1 hperf hM₀ hS (by omega : 2 ≤ j) hr₁ hr₁3 he₁ hr₁_lt hDR hD_r₁
        (by rw [hfac, hMM₀]) hcop_M₀r₁ hcop_M₀S hcop_r1S hS_rat
      have hR_v2 : R < 4 * j * (j + 1) * v ^ 2 :=
        Nat.lt_of_lt_of_le hstep.2.2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM₀_le_v 2))
      have hvR2j : v * R ^ (2 * j) < 2 * N := by
        have hvR_2M : v * R < 2 * M := by
          calc v * R ≤ v * D := Nat.mul_le_mul_left v hDR
            _ = sigma M := hsig_M.symm
            _ < 2 * M := hsigM_lt_2M
        have hexp : 2 * j = (2 * j - 1) + 1 := by omega
        calc v * R ^ (2 * j) = v * R ^ ((2 * j - 1) + 1) := congrArg (fun k => v * R ^ k) hexp
          _ = (v * R) * R ^ (2 * j - 1) := by rw [Nat.pow_succ]; ac_rfl
          _ < (2 * M) * S := Nat.mul_lt_mul_of_lt_of_le hvR_2M hC (by omega)
          _ = 2 * N := by rw [hfac]; ac_rfl
      have h2 := Nat.pow_lt_pow_left hvR2j (by decide : 2 ≠ 0)
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_pow] at h2
      have hmul : v ^ 2 * R ^ (4 * j + 1) < v ^ 2 * (16 * j * (j + 1) * N ^ 2) := by
        calc v ^ 2 * R ^ (4 * j + 1) = R * (v ^ 2 * R ^ (2 * j * 2)) := by
              have h4j : 4 * j + 1 = 2 * j * 2 + 1 := by omega
              rw [h4j, Nat.pow_succ R (2 * j * 2)]; ac_rfl
          _ < (4 * j * (j + 1) * v ^ 2) * (2 ^ 2 * N ^ 2) := Nat.mul_lt_mul_of_lt_of_lt hR_v2 h2
          _ = v ^ 2 * (16 * j * (j + 1) * N ^ 2) := by grind
      exact Nat.lt_of_mul_lt_mul_left hmul
    · -- Subcase C1: R^2 ≤ D => R^(2*j + 1) < 2 * N!
      have hR2_2M : R ^ 2 < 2 * M := by
        calc R ^ 2 ≤ D := hDR2
          _ = 1 * D := (Nat.one_mul D).symm
          _ ≤ v * D := Nat.mul_le_mul_right D hv_pos
          _ = sigma M := hsig_M.symm
          _ < 2 * M := hsigM_lt_2M
      have hlt : R ^ (2 * j + 1) < 2 * N := by
        have hexp : 2 * j + 1 = (2 * j - 1) + 2 := by omega
        calc R ^ (2 * j + 1) = R ^ 2 * R ^ (2 * j - 1) := by rw [hexp, Nat.pow_add]; ac_rfl
          _ < (2 * M) * S := Nat.mul_lt_mul_of_lt_of_le hR2_2M hC (by omega)
          _ = 2 * N := by rw [hfac]; ac_rfl
      have hc : 2 ^ 2 ≤ 16 * j * (j + 1) := by grind
      exact hfrom_2j1 2 hlt hc

/-- Corollary: `16 * j * (j + 1) < 2^(4*j + 1)` for all `j ≥ 3`, so `P_j(N) < 2 * N^(2/(4*j + 1))`. -/
theorem coeff_lt_two_pow {j : Nat} (hj : 3 ≤ j) : 16 * j * (j + 1) < 2 ^ (4 * j + 1) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h3 : j < 3
    · have hj3 : j = 2 := by omega
      subst hj3; decide
    · have hih := ih (by omega)
      have hpow : 2 ^ (4 * (j + 1) + 1) = 16 * 2 ^ (4 * j + 1) := by
        have : 4 * (j + 1) + 1 = (4 * j + 1) + 4 := by omega
        rw [this, Nat.pow_add]; ac_rfl
      rw [hpow]
      have h1 : 16 * (j + 1) * (j + 1 + 1) ≤ 16 * (16 * j * (j + 1)) := by grind
      omega

/-- Specialization of Theorem 3 to the third-largest prime factor (`j = 3`):
    `P_3(N)^13 < 192 * N^2` (improving Bibby-Vyncke-Zelinsky 2021's `(2N)^(1/6)` to `< 1.50 * N^(2/13)`). -/
theorem third_largest_prime_bound {N S M R : Nat}
    (hperf : IsOddPerfect N) (hR3 : 3 ≤ R) (hM : 1 < M) (hS : 1 < S)
    (hfac : N = M * S) (hcop_MS : Nat.gcd M S = 1)
    (hS_ge : ∀ p, IsPrime p → p ∣ S → R ≤ p)
    (hM_lt : ∀ r, IsPrime r → r ∣ M → r < R)
    (hS_rat : sigma S * (R - 1) ^ 3 < S * R ^ 3)
    (hS_lb : R ^ 7 ≤ S ∨ R ^ 6 ≤ S ∨ R ^ 5 ≤ S) :
    R ^ 13 < 192 * N ^ 2 := by
  have := jth_largest_prime_bound (j := 3) hperf (by decide) hR3 hM hS hfac hcop_MS hS_ge hM_lt hS_rat hS_lb
  simpa using this

/-- Specialization of Theorem 3 to the fourth-largest prime factor (`j = 4`):
    `P_4(N)^17 < 320 * N^2` (`P_4(N) < 1.41 * N^(2/17)`, beating `N^(1/8)`). -/
theorem fourth_largest_prime_bound {N S M R : Nat}
    (hperf : IsOddPerfect N) (hR3 : 3 ≤ R) (hM : 1 < M) (hS : 1 < S)
    (hfac : N = M * S) (hcop_MS : Nat.gcd M S = 1)
    (hS_ge : ∀ p, IsPrime p → p ∣ S → R ≤ p)
    (hM_lt : ∀ r, IsPrime r → r ∣ M → r < R)
    (hS_rat : sigma S * (R - 1) ^ 4 < S * R ^ 4)
    (hS_lb : R ^ 9 ≤ S ∨ R ^ 8 ≤ S ∨ R ^ 7 ≤ S) :
    R ^ 17 < 320 * N ^ 2 := by
  have := jth_largest_prime_bound (j := 4) hperf (by decide) hR3 hM hS hfac hcop_MS hS_ge hM_lt hS_rat hS_lb
  simpa using this

-- Verify exact axioms used by all main theorems.

end SecondLargestPrime
