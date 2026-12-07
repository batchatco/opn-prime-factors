import SecondLargestPrime
import Unconditional

/-!
# Linear-Gap `P_j(N)` Bound (`1/(2j+1)`) and Three-Prime Product Bound (`14/25`)

This module extends `SecondLargestPrime` and `Unconditional` (pure Lean 4 core + `Init`,
zero external dependencies) with two completely unconditional v2 headline theorems:

1. **Unconditional `omega_ge_four` (`4 ≤ omega N`):**
   Every odd perfect number has at least 4 distinct prime factors (elementary abundancy
   exclusion for `p₁ ≥ 5`, `p₂ ≥ 7`, `p₃ ≥ 17`, plus cyclotomic/order-mod-`p` exclusion of
   `{3, 5, 7}`, `{3, 5, 11}`, and `{3, 5, 13}`).
2. **Upgraded Theorem 1.3 (`theorem_1_3_linear_jth_largest_prime`):**
   For every odd perfect number `N` and every integer `j` with `1 ≤ j < omega N`,
     `P_j(N)^(2*j + 1) < 8 * j * N`
   (and for `j ≥ 2`, `P_j(N)^(2*j + 1) < 2^(2*j + 1) * N`).
   In particular, unconditionally for EVERY odd perfect number `N`:
     `P_3(N)^7 < 24 * N`   (`P_3(N) < 1.58 * N^(1/7)`).
3. **New Theorem 1.4 (`theorem_1_4_top_three_product`):**
   For EVERY odd perfect number `N`,
     `(P_1(N) * P_2(N) * P_3(N))^25 < 5^25 * N^14`
   (in fact `< 4.81 * N^(14/25)`, improving Bibby–Vyncke–Zelinsky's `(2N)^(3/5)` by `1/25`).
-/

namespace SecondLargestPrime

/-! =========================================================================
    PART 1: UNCONDITIONAL `4 ≤ omega N`
    ========================================================================= -/

/-- Helper: `sigmaPow p a` divides `sigmaPow p b` whenever `(a + 1) ∣ (b + 1)`. -/
theorem sigmaPow_dvd_of_succ_dvd {p a b : Nat} (hd : (a + 1) ∣ (b + 1)) :
    sigmaPow p a ∣ sigmaPow p b := by
  have hsplit : ∀ s t, 1 ≤ s → sigmaPow p (s + t) = sigmaPow p (s - 1) + p ^ s * sigmaPow p t := by
    intro s t hs
    induction t with
    | zero =>
      have h1 : s = (s - 1) + 1 := by omega
      have h2 : sigmaPow p ((s - 1) + 1) = sigmaPow p (s - 1) + p ^ ((s - 1) + 1) := rfl
      rw [Nat.add_zero, sigmaPow_zero, Nat.mul_one]
      calc sigmaPow p s = sigmaPow p ((s - 1) + 1) := congrArg (sigmaPow p) h1
        _ = sigmaPow p (s - 1) + p ^ ((s - 1) + 1) := h2
        _ = sigmaPow p (s - 1) + p ^ s := by rw [← h1]
    | succ t' iht =>
      have heq : s + (t' + 1) = (s + t') + 1 := by omega
      rw [heq, sigmaPow_succ, iht, sigmaPow_succ, Nat.mul_add, ← Nat.pow_add]
      have heq2 : s + t' + 1 = s + (t' + 1) := by omega
      rw [heq2, Nat.add_assoc]
  rcases hd with ⟨k, hk⟩
  have hk_pos : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | h; (· simp at hk); exact h
  have hgen : ∀ m, 1 ≤ m → sigmaPow p a ∣ sigmaPow p ((a + 1) * m - 1) := by
    intro m; induction m with
    | zero => omega
    | succ m' ih =>
      intro _
      by_cases hm0 : m' = 0
      · subst hm0; simp
      · have hih := ih (by omega)
        have h1 : (a + 1) * (m' + 1) - 1 = (a + 1) * m' + a := by grind
        rw [h1, hsplit ((a + 1) * m') a (Nat.mul_pos (by omega) (by omega))]
        exact Nat.dvd_add hih (Nat.dvd_mul_left _ _)
  have hres := hgen k hk_pos
  have heq : (a + 1) * k - 1 = b := by omega
  rw [heq] at hres
  exact hres

/-- Helper: `p^m % q` periodicity for small prime moduli. -/
private theorem three_pow_odd_mod7 (a : Nat) : 3 ^ (2 * a + 1) % 7 ≠ 1 := by
  have h6 : ∀ n, 3 ^ (n + 6) % 7 = 3 ^ n % 7 := by
    intro n; rw [Nat.pow_add, Nat.mul_mod]; change (3 ^ n % 7 * (729 % 7)) % 7 = _; simp
  have hmod : ∀ n, 3 ^ n % 7 = 3 ^ (n % 6) % 7 := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases hlt : n < 6
      · rw [Nat.mod_eq_of_lt hlt]
      · have heq : n = (n - 6) + 6 := by omega
        have hrem : (n - 6) % 6 = n % 6 := by omega
        rw [heq, h6, ih (n - 6) (by omega), hrem, ← heq]
  rw [hmod]
  have hr : (2 * a + 1) % 6 = 1 ∨ (2 * a + 1) % 6 = 3 ∨ (2 * a + 1) % 6 = 5 := by omega
  rcases hr with h | h | h <;> rw [h] <;> decide

private theorem three_pow_odd_mod5 (a : Nat) : 3 ^ (2 * a + 1) % 5 ≠ 1 := by
  have h4 : ∀ n, 3 ^ (n + 4) % 5 = 3 ^ n % 5 := by
    intro n; rw [Nat.pow_add, Nat.mul_mod]; change (3 ^ n % 5 * (81 % 5)) % 5 = _; simp
  have hmod : ∀ n, 3 ^ n % 5 = 3 ^ (n % 4) % 5 := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases hlt : n < 4
      · rw [Nat.mod_eq_of_lt hlt]
      · have heq : n = (n - 4) + 4 := by omega
        have hrem : (n - 4) % 4 = n % 4 := by omega
        rw [heq, h4, ih (n - 4) (by omega), hrem, ← heq]
  rw [hmod]
  have hr : (2 * a + 1) % 4 = 1 ∨ (2 * a + 1) % 4 = 3 := by omega
  rcases hr with h | h <;> rw [h] <;> decide

private theorem thirteen_pow_not_mod4_eq0_mod5 (n : Nat) (hn : n % 4 ≠ 0) : 13 ^ n % 5 ≠ 1 := by
  have h4 : ∀ m, 13 ^ (m + 4) % 5 = 13 ^ m % 5 := by
    intro m; rw [Nat.pow_add, Nat.mul_mod]; change (13 ^ m % 5 * (28561 % 5)) % 5 = _; simp
  have hmod : ∀ m, 13 ^ m % 5 = 13 ^ (m % 4) % 5 := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
      by_cases hlt : m < 4
      · rw [Nat.mod_eq_of_lt hlt]
      · have heq : m = (m - 4) + 4 := by omega
        have hrem : (m - 4) % 4 = m % 4 := by omega
        rw [heq, h4, ih (m - 4) (by omega), hrem, ← heq]
  rw [hmod]
  have hr : n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hr with h | h | h <;> rw [h] <;> decide

private theorem five_pow_mod7_eq1_iff (n : Nat) (h : 5 ^ n % 7 = 1) : 6 ∣ n := by
  have h6 : ∀ m, 5 ^ (m + 6) % 7 = 5 ^ m % 7 := by
    intro m; rw [Nat.pow_add, Nat.mul_mod]; change (5 ^ m % 7 * (15625 % 7)) % 7 = _; simp
  have hmod : ∀ m, 5 ^ m % 7 = 5 ^ (m % 6) % 7 := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
      by_cases hlt : m < 6
      · rw [Nat.mod_eq_of_lt hlt]
      · have heq : m = (m - 6) + 6 := by omega
        have hrem : (m - 6) % 6 = m % 6 := by omega
        rw [heq, h6, ih (m - 6) (by omega), hrem, ← heq]
  rw [hmod] at h
  have hr : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases hr with h0 | h1 | h2 | h3 | h4 | h5
  · exact Nat.dvd_of_mod_eq_zero h0
  · rw [h1] at h; exact absurd h (by decide)
  · rw [h2] at h; exact absurd h (by decide)
  · rw [h3] at h; exact absurd h (by decide)
  · rw [h4] at h; exact absurd h (by decide)
  · rw [h5] at h; exact absurd h (by decide)

private theorem eleven_sigmaPow_mod5 (e : Nat) : sigmaPow 11 e % 5 = (e + 1) % 5 := by
  induction e with
  | zero => simp [sigmaPow]
  | succ k ih =>
    have hpow : 11 ^ (k + 1) % 5 = 1 := by
      have hgen : ∀ m, 11 ^ m % 5 = 1 := by
        intro m; induction m with
        | zero => simp
        | succ m' ihm => rw [Nat.pow_succ, Nat.mul_mod, ihm]
      exact hgen (k + 1)
    rw [sigmaPow_succ, Nat.add_mod, ih, hpow]
    omega

/-- Helper: if `r ∣ sigmaPow p e` with `r ≥ 2`, then `p^(e+1) % r = 1`. -/
private theorem pow_succ_mod_eq1_of_dvd_sigmaPow {p e r : Nat} (hp : 1 ≤ p) (hr : 2 ≤ r)
    (hd : r ∣ sigmaPow p e) : p ^ (e + 1) % r = 1 := by
  have h1 := sigmaPow_mul_pred p e hp
  rcases hd with ⟨k, hk⟩
  rw [hk] at h1
  have hmod : ((p - 1) * (r * k) + 1) % r = 1 % r := by
    have : (p - 1) * (r * k) = r * ((p - 1) * k) := by ac_rfl
    rw [this, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]
  rw [h1] at hmod
  rwa [Nat.mod_eq_of_lt (by omega : 1 < r)] at hmod

/-- Helper: if `d ≥ 2` is coprime to `2, p₁, p₂, p₃` and `N = p₁^e₁ * (p₂^e₂ * p₃^e₃)`, then `¬ d ∣ 2 * N`. -/
private theorem not_dvd_two_N_of_coprime {N p₁ p₂ p₃ d : Nat}
    (hfac : N = p₁ ^ vp p₁ N * (p₂ ^ vp p₂ N * p₃ ^ vp p₃ N)) (hd2 : 2 ≤ d)
    (hc2 : Nat.gcd d 2 = 1) (hc1 : Nat.gcd d p₁ = 1) (hc2' : Nat.gcd d p₂ = 1) (hc3 : Nat.gcd d p₃ = 1) :
    ¬ d ∣ 2 * N := by
  intro hd
  have hcop : Nat.gcd d (2 * N) = 1 := by
    rw [hfac]
    exact Nat.Coprime.mul_right hc2
      (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ hc1)
        (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ hc2') (Nat.Coprime.pow_right _ hc3)))
  have h1 : d ∣ Nat.gcd d (2 * N) := Nat.dvd_gcd (Nat.dvd_refl d) hd
  rw [hcop] at h1
  have := Nat.le_of_dvd (by decide : 0 < 1) h1
  omega

/-- **Unconditional `4 ≤ omega N`:** Every odd perfect number has at least 4 distinct prime factors. -/
theorem omega_ge_four {N : Nat} (hperf : IsOddPerfect N) : 4 ≤ omega N := by
  have h3 := omega_ge_three hperf
  unfold omega at h3 ⊢
  have hfac := eq_blockProd_primeFactors hperf.1
  have hinc := strictlyInc_primeFactors N
  have hmem : ∀ p ∈ primeFactors N, IsPrime p ∧ p % 2 = 1 ∧ 3 ≤ p :=
    fun p hp => odd_prime_of_mem_primeFactors hperf hp
  cases hpf : primeFactors N with
  | nil => rw [hpf] at h3; simp at h3
  | cons p₁ tl1 =>
    cases tl1 with
    | nil => rw [hpf] at h3; simp at h3
    | cons p₂ tl2 =>
      cases tl2 with
      | nil => rw [hpf] at h3; simp at h3
      | cons p₃ tl3 =>
        cases tl3 with
        | cons _ _ => simp only [List.length_cons]; omega
        | nil =>
          exfalso
          rw [hpf] at hfac hinc
          simp only [blockProd, Nat.mul_one] at hfac
          have hp1 := hmem p₁ (by rw [hpf]; exact List.Mem.head _)
          have hp2 := hmem p₂ (by rw [hpf]; exact List.Mem.tail _ (List.Mem.head _))
          have hp3 := hmem p₃ (by rw [hpf]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
          have h12 : p₁ < p₂ := hinc.1
          have h23 : p₂ < p₃ := hinc.2.1
          have hsigN : sigma N = sigmaPow p₁ (vp p₁ N) * sigmaPow p₂ (vp p₂ N) * sigmaPow p₃ (vp p₃ N) := by
            have h1 := sigma_blockProd (n := N) (L := [p₁, p₂, p₃])
              (by rw [← hpf]; exact strictlyInc_nodup (strictlyInc_primeFactors N))
              (fun p hp => (hmem p (hpf ▸ hp)).1)
            simp only [blockProd, Nat.mul_one, List.foldr] at h1
            rw [← hfac] at h1
            rw [h1]; ac_rfl
          -- Abundancy bound helper for 3 primes:
          have habund : ∀ a b c, 2 ≤ a → 2 ≤ b → 2 ≤ c → a ≤ p₁ → b ≤ p₂ → c ≤ p₃ →
              2 * (a - 1) * (b - 1) * (c - 1) < a * b * c := by
            intro a b c ha hb hc ha1 hb2 hc3
            have hr1 := sigma_prime_pow_ratio_lt (a := vp p₁ N) hp1.1 ha ha1
            have hr2 := sigma_prime_pow_ratio_lt (a := vp p₂ N) hp2.1 hb hb2
            have hr3 := sigma_prime_pow_ratio_lt (a := vp p₃ N) hp3.1 hc hc3
            rw [sigma_prime_pow hp1.1] at hr1
            rw [sigma_prime_pow hp2.1] at hr2
            rw [sigma_prime_pow hp3.1] at hr3
            have hm12 := Nat.mul_lt_mul_of_lt_of_lt hr1 hr2
            have hm123 := Nat.mul_lt_mul_of_lt_of_lt hm12 hr3
            have hlhs : 2 * (a - 1) * (b - 1) * (c - 1) * N =
                sigmaPow p₁ (vp p₁ N) * (a - 1) * (sigmaPow p₂ (vp p₂ N) * (b - 1)) *
                (sigmaPow p₃ (vp p₃ N) * (c - 1)) := by
              have h2N := hperf.2.2
              rw [hsigN] at h2N
              calc 2 * (a - 1) * (b - 1) * (c - 1) * N
                  = (2 * N) * ((a - 1) * (b - 1) * (c - 1)) := by ac_rfl
                _ = (sigmaPow p₁ (vp p₁ N) * sigmaPow p₂ (vp p₂ N) * sigmaPow p₃ (vp p₃ N)) *
                    ((a - 1) * (b - 1) * (c - 1)) := by rw [← h2N]
                _ = _ := by ac_rfl
            have hrhs : a * b * c * N =
                p₁ ^ vp p₁ N * a * (p₂ ^ vp p₂ N * b) * (p₃ ^ vp p₃ N * c) := by
              calc a * b * c * N = a * b * c * (p₁ ^ vp p₁ N * (p₂ ^ vp p₂ N * p₃ ^ vp p₃ N)) := by
                    exact congrArg (a * b * c * ·) hfac
                _ = p₁ ^ vp p₁ N * a * (p₂ ^ vp p₂ N * b) * (p₃ ^ vp p₃ N * c) := by ac_rfl
            have hNlt : (2 * (a - 1) * (b - 1) * (c - 1)) * N < (a * b * c) * N := by
              rw [hlhs, hrhs]; exact hm123
            exact Nat.lt_of_mul_lt_mul_right hNlt
          -- Rule out p₁ ≥ 5 (gives p₂ ≥ 7, p₃ ≥ 11, 2*4*6*10 = 480 > 385)
          have hp1_eq3 : p₁ = 3 := by
            by_cases h5 : 5 ≤ p₁
            · have hp2_ge7 : 7 ≤ p₂ := by omega
              have hp3_ge11 : 11 ≤ p₃ := by
                have hne9 : p₃ ≠ 9 := fun heq => by subst heq; rcases hp3.1.2 3 (by decide) with h | h <;> omega
                omega
              have := habund 5 7 11 (by decide) (by decide) (by decide) h5 hp2_ge7 hp3_ge11
              omega
            · omega
          subst hp1_eq3
          -- Rule out p₂ ≥ 7 (gives p₃ ≥ 11, 2*2*6*10 = 240 > 231)
          have hp2_eq5 : p₂ = 5 := by
            by_cases h7 : 7 ≤ p₂
            · have hp3_ge11 : 11 ≤ p₃ := by
                have hne9 : p₃ ≠ 9 := fun heq => by subst heq; rcases hp3.1.2 3 (by decide) with h | h <;> omega
                omega
              have := habund 3 7 11 (by decide) (by decide) (by decide) (by decide) h7 hp3_ge11
              omega
            · omega
          subst hp2_eq5
          -- Rule out p₃ ≥ 17 (gives 2*2*4*16 = 256 > 255)
          have hp3_le16 : p₃ ≤ 16 := by
            by_cases h17 : 17 ≤ p₃
            · have := habund 3 5 17 (by decide) (by decide) (by decide) (by decide) (by decide) h17
              omega
            · omega
          -- Since p₃ > 5 is an odd prime ≤ 16, p₃ ∈ {7, 11, 13}:
          have hp3_cases : p₃ = 7 ∨ p₃ = 11 ∨ p₃ = 13 := by
            have h9 : p₃ ≠ 9 := fun heq => by
              subst heq; rcases hp3.1.2 3 (by decide) with h | h <;> omega
            have h15 : p₃ ≠ 15 := fun heq => by
              subst heq; rcases hp3.1.2 3 (by decide) with h | h <;> omega
            omega
          rcases euler_odd_perfect hperf with ⟨q, hq_mem, hq4, hvq4, heuler⟩
          rw [hpf] at hq_mem
          have h2N_eq : 2 * N = sigmaPow 3 (vp 3 N) * sigmaPow 5 (vp 5 N) * sigmaPow p₃ (vp p₃ N) := by
            rw [← hperf.2.2, hsigN]
          rcases hp3_cases with rfl | rfl | rfl
          · -- Case [3, 5, 7]: unique q ≡ 1 (mod 4) is q = 5, so 3, 7 have even valuations!
            have hq5 : q = 5 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq_mem; omega
            subst hq5
            have hv3_ev : vp 3 N % 2 = 0 := (heuler 3 (by rw [hpf]; exact List.Mem.head _) (by decide)).2
            have h7_dvd : 7 ∣ sigmaPow 3 (vp 3 N) * sigmaPow 5 (vp 5 N) * sigmaPow 7 (vp 7 N) := by
              rw [← h2N_eq]; exact Nat.dvd_trans ((mem_primeFactors_iff hperf.1).mp (by rw [hpf]; simp)).2 (Nat.dvd_mul_left _ _)
            have h7_nd7 : ¬ 7 ∣ sigmaPow 7 (vp 7 N) := not_dvd_sigmaPow hp3.1 (vp 7 N)
            have h7_nd3 : ¬ 7 ∣ sigmaPow 3 (vp 3 N) := by
              intro hd
              have hmod := pow_succ_mod_eq1_of_dvd_sigmaPow (by decide : 1 ≤ 3) (by decide : 2 ≤ 7) hd
              have heq : vp 3 N + 1 = 2 * (vp 3 N / 2) + 1 := by omega
              rw [heq] at hmod; exact three_pow_odd_mod7 (vp 3 N / 2) hmod
            have h7_dvd5 : 7 ∣ sigmaPow 5 (vp 5 N) := by
              rcases prime_dvd_mul hp3.1 h7_dvd with h12 | h3
              · rcases prime_dvd_mul hp3.1 h12 with h1 | h2
                · exact absurd h1 h7_nd3
                · exact h2
              · exact absurd h3 h7_nd7
            have hmod5 := pow_succ_mod_eq1_of_dvd_sigmaPow (by decide : 1 ≤ 5) (by decide : 2 ≤ 7) h7_dvd5
            have h6_dvd : 6 ∣ vp 5 N + 1 := five_pow_mod7_eq1_iff _ hmod5
            have h3_dvd : 3 ∣ vp 5 N + 1 := Nat.dvd_trans (by decide : 3 ∣ 6) h6_dvd
            have h31_dvd : 31 ∣ sigmaPow 5 (vp 5 N) := by
              have := sigmaPow_dvd_of_succ_dvd (p := 5) (a := 2) (b := vp 5 N) h3_dvd
              simpa [sigmaPow] using this
            have h31_2N : 31 ∣ 2 * N := by
              rw [h2N_eq]
              exact Nat.dvd_trans h31_dvd (Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _))
            exact not_dvd_two_N_of_coprime hfac (by decide : 2 ≤ 31)
              (by decide) (by decide) (by decide) (by decide) h31_2N
          · -- Case [3, 5, 11]: unique q ≡ 1 (mod 4) is q = 5; nothing in {3, 5, 11} can supply 5 without 3221!
            have hq5 : q = 5 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq_mem; omega
            subst hq5
            have hv3_ev : vp 3 N % 2 = 0 := (heuler 3 (by rw [hpf]; exact List.Mem.head _) (by decide)).2
            have h5_dvd : 5 ∣ sigmaPow 3 (vp 3 N) * sigmaPow 5 (vp 5 N) * sigmaPow 11 (vp 11 N) := by
              rw [← h2N_eq]; exact Nat.dvd_trans ((mem_primeFactors_iff hperf.1).mp (by rw [hpf]; simp)).2 (Nat.dvd_mul_left _ _)
            have h5_nd5 : ¬ 5 ∣ sigmaPow 5 (vp 5 N) := not_dvd_sigmaPow hp2.1 (vp 5 N)
            have h5_nd3 : ¬ 5 ∣ sigmaPow 3 (vp 3 N) := by
              intro hd
              have hmod := pow_succ_mod_eq1_of_dvd_sigmaPow (by decide : 1 ≤ 3) (by decide : 2 ≤ 5) hd
              have heq : vp 3 N + 1 = 2 * (vp 3 N / 2) + 1 := by omega
              rw [heq] at hmod; exact three_pow_odd_mod5 (vp 3 N / 2) hmod
            have h5_dvd11 : 5 ∣ sigmaPow 11 (vp 11 N) := by
              rcases prime_dvd_mul hp2.1 h5_dvd with h12 | h3
              · rcases prime_dvd_mul hp2.1 h12 with h1 | h2
                · exact absurd h1 h5_nd3
                · exact absurd h2 h5_nd5
              · exact h3
            have h5_succ : 5 ∣ vp 11 N + 1 := by
              have h0 := Nat.mod_eq_zero_of_dvd h5_dvd11
              rw [eleven_sigmaPow_mod5] at h0
              exact Nat.dvd_of_mod_eq_zero h0
            have h16105_dvd : 16105 ∣ sigmaPow 11 (vp 11 N) := by
              have := sigmaPow_dvd_of_succ_dvd (p := 11) (a := 4) (b := vp 11 N) h5_succ
              simpa [sigmaPow] using this
            have h3221_dvd : 3221 ∣ 2 * N := by
              rw [h2N_eq]
              exact Nat.dvd_trans (by decide : 3221 ∣ 16105) (Nat.dvd_trans h16105_dvd (Nat.dvd_mul_left _ _))
            exact not_dvd_two_N_of_coprime hfac (by decide : 2 ≤ 3221)
              (by decide) (by decide) (by decide) (by decide) h3221_dvd
          · -- Case [3, 5, 13]: q ∈ {5, 13}, so 3 has even valuation and 13 has valuation ≢ 3 (mod 4); nothing supplies 5!
            have hq513 : q = 5 ∨ q = 13 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq_mem; omega
            have hv3_ev : vp 3 N % 2 = 0 := (heuler 3 (by rw [hpf]; exact List.Mem.head _) (by omega)).2
            have hv13_not3 : (vp 13 N + 1) % 4 ≠ 0 := by
              rcases hq513 with rfl | rfl
              · have := (heuler 13 (by rw [hpf]; simp) (by decide)).2; omega
              · omega
            have h5_dvd : 5 ∣ sigmaPow 3 (vp 3 N) * sigmaPow 5 (vp 5 N) * sigmaPow 13 (vp 13 N) := by
              rw [← h2N_eq]; exact Nat.dvd_trans ((mem_primeFactors_iff hperf.1).mp (by rw [hpf]; simp)).2 (Nat.dvd_mul_left _ _)
            have h5_nd5 : ¬ 5 ∣ sigmaPow 5 (vp 5 N) := not_dvd_sigmaPow hp2.1 (vp 5 N)
            have h5_nd3 : ¬ 5 ∣ sigmaPow 3 (vp 3 N) := by
              intro hd
              have hmod := pow_succ_mod_eq1_of_dvd_sigmaPow (by decide : 1 ≤ 3) (by decide : 2 ≤ 5) hd
              have heq : vp 3 N + 1 = 2 * (vp 3 N / 2) + 1 := by omega
              rw [heq] at hmod; exact three_pow_odd_mod5 (vp 3 N / 2) hmod
            have h5_nd13 : ¬ 5 ∣ sigmaPow 13 (vp 13 N) := by
              intro hd
              have hmod := pow_succ_mod_eq1_of_dvd_sigmaPow (by decide : 1 ≤ 13) (by decide : 2 ≤ 5) hd
              exact thirteen_pow_not_mod4_eq0_mod5 (vp 13 N + 1) hv13_not3 hmod
            rcases prime_dvd_mul hp2.1 h5_dvd with h12 | h3
            · rcases prime_dvd_mul hp2.1 h12 with h1 | h2
              · exact h5_nd3 h1
              · exact h5_nd5 h2
            · exact h5_nd13 h3

/-! =========================================================================
    PART 2: LINEAR-GAP BOUND `P_j(N)^(2*j + 1) < 8 * j * N` (1 ≤ j < ω(N))
    ========================================================================= -/

/-- Integer Bernoulli inequality: `(R - j) * R^(j - 1) ≤ (R - 1)^j` for `1 ≤ j < R`. -/
theorem bernoulli_nat {R j : Nat} (hj : 1 ≤ j) (hR : j < R) :
    (R - j) * R ^ (j - 1) ≤ (R - 1) ^ j := by
  induction j with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hih := ih (by omega) (by omega)
      have h1 : (R - (k + 1)) * R ≤ (R - 1) * (R - k) := by
        have ha : (R - (k + 1)) * R + (k + 1) * R = R * R := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        have hb : (R - 1) * (R - k) + (R - k) + k * R = R * R := by
          have h2 : (R - 1) * (R - k) + (R - k) = R * (R - k) := by
            calc (R - 1) * (R - k) + (R - k) = (R - 1 + 1) * (R - k) := by rw [Nat.add_mul, Nat.one_mul]
              _ = R * (R - k) := by rw [Nat.sub_add_cancel (by omega)]
          have h3 : R * (R - k) + R * k = R * R := by
            rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
          rw [h2]; rw [Nat.mul_comm k R]; exact h3
        have hc : (k + 1) * R = k * R + R := by rw [Nat.add_mul, Nat.one_mul]
        omega
      calc (R - (k + 1)) * R ^ (k + 1 - 1)
          = (R - (k + 1)) * (R * R ^ (k - 1)) := by
            have : k + 1 - 1 = (k - 1) + 1 := by omega
            rw [this, Nat.pow_succ, Nat.mul_comm (R ^ (k - 1)) R]
        _ = ((R - (k + 1)) * R) * R ^ (k - 1) := by ac_rfl
        _ ≤ ((R - 1) * (R - k)) * R ^ (k - 1) := Nat.mul_le_mul_right _ h1
        _ = (R - 1) * ((R - k) * R ^ (k - 1)) := by ac_rfl
        _ ≤ (R - 1) * (R - 1) ^ k := Nat.mul_le_mul_left _ hih
        _ = (R - 1) ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- Decomposition `sigmaPow r e = sigmaPow r (e - a - 1) + r^(e - a) * sigmaPow r a` for `a < e`. -/
theorem sigmaPow_split (r e a : Nat) (ha : a < e) :
    sigmaPow r e = sigmaPow r (e - a - 1) + r ^ (e - a) * sigmaPow r a := by
  have hgen : ∀ s t, 1 ≤ s → sigmaPow r (s + t) = sigmaPow r (s - 1) + r ^ s * sigmaPow r t := by
    intro s t hs
    induction t with
    | zero =>
      have h1 : s = (s - 1) + 1 := by omega
      have h2 : sigmaPow r ((s - 1) + 1) = sigmaPow r (s - 1) + r ^ ((s - 1) + 1) := rfl
      rw [Nat.add_zero, sigmaPow_zero, Nat.mul_one]
      calc sigmaPow r s = sigmaPow r ((s - 1) + 1) := congrArg (sigmaPow r) h1
        _ = sigmaPow r (s - 1) + r ^ ((s - 1) + 1) := h2
        _ = sigmaPow r (s - 1) + r ^ s := by rw [← h1]
    | succ t' ih =>
      have heq : s + (t' + 1) = (s + t') + 1 := by omega
      rw [heq, sigmaPow_succ, ih, sigmaPow_succ, Nat.mul_add, ← Nat.pow_add]
      have heq2 : s + t' + 1 = s + (t' + 1) := by omega
      rw [heq2, Nat.add_assoc]
  have heq : e = (e - a) + a := by omega
  calc sigmaPow r e = sigmaPow r ((e - a) + a) := congrArg (sigmaPow r) heq
    _ = sigmaPow r (e - a - 1) + r ^ (e - a) * sigmaPow r a := hgen (e - a) a (by omega)

/-- `sigma n` is odd whenever `n` is an odd square (`n = w^2`, `w` odd). -/
theorem sigma_odd_of_odd_square {n : Nat} (hn : 0 < n) (hodd : n % 2 = 1)
    (hev : ∀ p ∈ primeFactors n, vp p n % 2 = 0) : sigma n % 2 = 1 := by
  have hfac := eq_blockProd_primeFactors hn
  have hL : ∀ p ∈ primeFactors n, IsPrime p ∧ p ∣ n := fun p hp => (mem_primeFactors_iff hn).mp hp
  have hsig := sigma_blockProd (n := n) (strictlyInc_nodup (strictlyInc_primeFactors n))
    (fun p hp => (hL p hp).1)
  rw [← hfac] at hsig
  rw [hsig]
  have hgen : ∀ L : List Nat, (∀ p ∈ L, p ∈ primeFactors n) →
      (L.foldr (fun p acc => sigmaPow p (vp p n) * acc) 1) % 2 = 1 := by
    intro L; induction L with
    | nil => intro _; simp
    | cons a tl ih =>
      intro hall
      simp only [List.foldr]
      have ha_mem := hall a (List.Mem.head tl)
      have ha_odd : a % 2 = 1 := by
        rcases (hL a ha_mem).2 with ⟨k, hk⟩
        by_cases h : a % 2 = 1; (· exact h)
        exfalso; have h0 : a % 2 = 0 := by omega
        have : n % 2 = 0 := by rw [hk, Nat.mul_mod, h0, Nat.zero_mul]
        omega
      have ha_ev := hev a ha_mem
      have hsig_a : sigmaPow a (vp a n) % 2 = 1 := by
        have h := sigmaPow_even_odd ha_odd (vp a n / 2)
        have heq : 2 * (vp a n / 2) = vp a n := by omega
        rw [heq] at h; exact h
      rw [Nat.mul_mod, hsig_a, ih (fun r hr => hall r (List.Mem.tail a hr))]
  exact hgen (primeFactors n) (fun _ h => h)

/-- Helper: if `n₀ ∣ M` with `gcd(n₀, M/n₀) = 1` and every prime factor of `M` has even valuation in `M`,
    then every prime factor of `n₀` has even valuation in `n₀`. -/
theorem even_vp_of_coprime_dvd {n₀ k : Nat} (hn₀ : 0 < n₀) (hk : 0 < k)
    (hcop : Nat.gcd n₀ k = 1)
    (hev : ∀ p ∈ primeFactors (n₀ * k), vp p (n₀ * k) % 2 = 0) :
    ∀ p ∈ primeFactors n₀, vp p n₀ % 2 = 0 := by
  intro p hp
  have ⟨hpr, hpd⟩ := (mem_primeFactors_iff hn₀).mp hp
  have hp_mk : p ∈ primeFactors (n₀ * k) :=
    (mem_primeFactors_iff (Nat.mul_pos hn₀ hk)).mpr ⟨hpr, Nat.dvd_trans hpd (Nat.dvd_mul_right _ _)⟩
  have hnd_k : ¬ p ∣ k := by
    intro hpk
    have : p ∣ Nat.gcd n₀ k := Nat.dvd_gcd hpd hpk
    rw [hcop] at this
    have := Nat.le_of_dvd (by decide : 0 < 1) this; have := hpr.1; omega
  rcases extract_prime_pow hpr hn₀ hpd with ⟨e, n', _, hn', hfac, _, hnd'⟩
  have h1 : vp p n₀ = e := by rw [hfac]; exact vp_of_exact_pow hpr hn' hnd'
  have h2 : vp p (n₀ * k) = e := by
    have hfac2 : n₀ * k = p ^ e * (n' * k) := by rw [hfac]; ac_rfl
    have hnd2 : ¬ p ∣ n' * k := by
      intro hd; rcases prime_dvd_mul hpr hd with h | h; (· exact hnd' h); exact hnd_k h
    rw [hfac2]; exact vp_of_exact_pow hpr (Nat.mul_pos hn' hk) hnd2
  have := hev p hp_mk
  omega

/-- **Core Linear-Gap Theorem (`P_j(N)^(2*j + 1) < 8 * j * N`):**
    If `N = M * S` is odd perfect (`gcd M S = 1`, `M > 1`, `S > 1`, `R ≥ 3`, `j ≥ 1`,
    every prime dividing `S` is `≥ R`, `sigma S * (R - 1)^j < S * R^j`, and either
    `R^(2*j) ≤ S` or `R^(2*j - 1) ≤ S` with `M` an odd square), then `R^(2*j + 1) < 8 * j * N`. -/
theorem jth_largest_prime_linear_bound {N S M R j : Nat}
    (hperf : IsOddPerfect N)
    (hj : 1 ≤ j) (hR3 : 3 ≤ R) (hM : 1 < M) (hS : 1 < S)
    (hfac : N = M * S) (hcop_MS : Nat.gcd M S = 1)
    (hS_ge : ∀ p, IsPrime p → p ∣ S → R ≤ p)
    (hS_rat : sigma S * (R - 1) ^ j < S * R ^ j)
    (hS_case : R ^ (2 * j) ≤ S ∨ (R ^ (2 * j - 1) ≤ S ∧ ∀ p ∈ primeFactors M, vp p M % 2 = 0)) :
    R ^ (2 * j + 1) < 8 * j * N := by
  have hM_pos : 0 < M := by omega
  have hS_pos : 0 < S := by omega
  rcases hS_case with hS_2j | ⟨hS_lb, hM_sq⟩
  · -- Case A/B: R^(2*j) ≤ S. Step-0 abundancy gap gives R < 2*j*M, so R^(2*j+1) < 2*j*N < 8*j*N!
    have hR_lt : R < 2 * j * M := abundancy_gap_step0 hperf hM_pos hS hj (by omega) hfac hcop_MS hS_rat
    calc R ^ (2 * j + 1) = R * R ^ (2 * j) := by rw [Nat.pow_succ, Nat.mul_comm]
      _ < (2 * j * M) * S := Nat.mul_lt_mul_of_lt_of_le hR_lt hS_2j hS_pos
      _ = 2 * j * N := by rw [hfac]; ac_rfl
      _ < 8 * j * N := by
        have hN : 0 < j * N := Nat.mul_pos (by omega) hperf.1
        calc 2 * j * N = 2 * (j * N) := by ac_rfl
          _ < 8 * (j * N) := Nat.mul_lt_mul_of_pos_right (by decide) hN
          _ = 8 * j * N := by ac_rfl
  · -- Case C: R^(2*j - 1) ≤ S and M is an odd square!
    have hsig_N : sigma M * sigma S = 2 * (M * S) := by
      rw [← sigma_mul_coprime hM_pos hS_pos hcop_MS, ← hfac]; exact hperf.2.2
    have hsigM_lt_2M : sigma M < 2 * M := proper_divisor_deficient hperf hM_pos hS hfac hcop_MS
    have hsigS_lt_2S : sigma S < 2 * S :=
      proper_divisor_deficient hperf hS_pos hM (by rw [hfac, Nat.mul_comm]) (Nat.Coprime.symm hcop_MS)
    rcases split_S_part (sigma_pos hM_pos) hS_pos hS_ge with
      ⟨v, D, hv_pos, _, hsigM_vD, hcop_vS, hD_cases⟩
    rcases hD_cases with rfl | ⟨hP_prime, hP_dvd_S, hP_ge_R⟩ | hR2_le_D
    · -- D = 1 impossible: S ∣ sigma S contradicts S < sigma S < 2*S
      exfalso
      rw [Nat.mul_one] at hsigM_vD
      have hS_dvd_sigS : S ∣ sigma S := by
        have hdiv : S ∣ v * sigma S := ⟨2 * M, by rw [← hsigM_vD, hsig_N]; ac_rfl⟩
        exact Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.symm hcop_vS) hdiv
      rcases hS_dvd_sigS with ⟨k, hk⟩
      have hS_lt := sigma_gt_self hS
      have hk2 : 2 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | h; (· simp at hk; omega)
        by_cases hk1 : k = 1; (· subst hk1; simp at hk; omega); omega
      have : 2 * S ≤ sigma S := by
        rw [hk]; calc 2 * S = S * 2 := by ac_rfl
          _ ≤ S * k := Nat.mul_le_mul_left S hk2
      omega
    · -- Case C2: D = P_* is a single prime ≥ R with gcd(v, S) = 1!
      have hP_pos : 0 < D := by have := hP_prime.1; omega
      -- Step 1: gcd(v, S) = 1 and v * (D * sigma S) = (2 * M) * S => v ∣ 2 * M!
      have hv_dvd_2M : v ∣ 2 * M := by
        have hdiv : v ∣ S * (2 * M) := ⟨D * sigma S, by
          calc S * (2 * M) = 2 * (M * S) := by ac_rfl
            _ = sigma M * sigma S := hsig_N.symm
            _ = (v * D) * sigma S := by rw [hsigM_vD]
            _ = v * (D * sigma S) := by ac_rfl⟩
        exact Nat.Coprime.dvd_of_dvd_mul_left hcop_vS hdiv
      -- Step 2: Extract component r^e ∥ M supplying D; write M = n₀ * r^e.
      rcases component_extract_prime hP_prime hM_pos ⟨v, by rw [hsigM_vD, Nat.mul_comm]⟩ with
        ⟨r, e, n₀, hr_prime, he_pos, hn₀_pos, hM_eq, hcop_n0r, _, hD_dvd_sig⟩
      have hr_odd : r % 2 = 1 := by
        have hr_dvd_N : r ∣ N := by
          rw [hfac, hM_eq]
          have h1 : r ∣ r ^ e := ⟨r ^ (e - 1), by rw [Nat.mul_comm, ← Nat.pow_succ]; exact congrArg (r ^ ·) (by omega)⟩
          exact Nat.dvd_trans h1 (Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _))
        rcases hr_dvd_N with ⟨k, hk⟩
        by_cases h : r % 2 = 1; (· exact h)
        exfalso; have h0 : r % 2 = 0 := by omega
        have : N % 2 = 0 := by rw [hk, Nat.mul_mod, h0, Nat.zero_mul]
        have := hperf.2.1; omega
      have hr3 : 3 ≤ r := odd_prime_ge_three hr_prime hr_odd
      have hre_pos : 0 < r ^ e := Nat.pow_pos (by omega)
      have hsigM_split : sigma n₀ * sigmaPow r e = v * D := by
        rw [← hsigM_vD, hM_eq, sigma_mul_coprime hn₀_pos hre_pos hcop_n0r, sigma_prime_pow hr_prime e]
      have hsig_n0_dvd_v : sigma n₀ ∣ v := by
        rcases hD_dvd_sig with ⟨k, hk⟩
        rw [hk] at hsigM_split
        have h1 : D * (sigma n₀ * k) = D * v := by
          calc D * (sigma n₀ * k) = sigma n₀ * (D * k) := by ac_rfl
            _ = v * D := hsigM_split
            _ = D * v := by ac_rfl
        exact ⟨k, (Nat.mul_left_cancel hP_pos h1).symm⟩
      -- Since n₀ is an odd square, sigma n₀ is odd!
      have hn0_odd : n₀ % 2 = 1 := by
        have hn0_dvd_N : n₀ ∣ N := by rw [hfac, hM_eq]; exact Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)
        rcases hn0_dvd_N with ⟨k, hk⟩
        by_cases h : n₀ % 2 = 1; (· exact h)
        exfalso; have h0 : n₀ % 2 = 0 := by omega
        have : N % 2 = 0 := by rw [hk, Nat.mul_mod, h0, Nat.zero_mul]
        have := hperf.2.1; omega
      have hsig_n0_odd : sigma n₀ % 2 = 1 := by
        apply sigma_odd_of_odd_square hn₀_pos hn0_odd
        exact even_vp_of_coprime_dvd hn₀_pos hre_pos hcop_n0r (hM_eq ▸ hM_sq)
      -- sigma n₀ ∣ v ∣ 2 * n₀ * r^e and sigma n₀ odd => sigma n₀ ∣ n₀ * r^e!
      have hsig_n0_dvd_M : sigma n₀ ∣ n₀ * r ^ e := by
        have h2 : sigma n₀ ∣ 2 * (n₀ * r ^ e) := by rw [← hM_eq]; exact Nat.dvd_trans hsig_n0_dvd_v hv_dvd_2M
        have hcop2 : Nat.gcd (sigma n₀) 2 = 1 := by
          have h2p : IsPrime 2 := isPrimeBool_iff.mp (by decide)
          exact Nat.Coprime.symm (prime_coprime_of_not_dvd h2p (fun hd => by
            have := Nat.mod_eq_zero_of_dvd hd; omega))
        exact Nat.Coprime.dvd_of_dvd_mul_left hcop2 h2
      -- Write g = gcd(n₀, sigma n₀), n₀ = g * n₁, sigma n₀ = g * s₁ with gcd(n₁, s₁) = 1.
      let g := Nat.gcd n₀ (sigma n₀)
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left (sigma n₀) hn₀_pos
      rcases Nat.gcd_dvd_left n₀ (sigma n₀) with ⟨n₁, hn1_eq⟩
      rcases Nat.gcd_dvd_right n₀ (sigma n₀) with ⟨s₁, hs1_eq⟩
      have hcop_n1s1 : Nat.gcd n₁ s₁ = 1 := by
        have h1 : g * Nat.gcd n₁ s₁ = g * 1 := by
          calc g * Nat.gcd n₁ s₁ = Nat.gcd (g * n₁) (g * s₁) := (Nat.gcd_mul_left g n₁ s₁).symm
            _ = Nat.gcd n₀ (sigma n₀) := by rw [← hn1_eq, ← hs1_eq]
            _ = g * 1 := (Nat.mul_one g).symm
        exact Nat.mul_left_cancel hg_pos h1
      have hs1_dvd_re : s₁ ∣ r ^ e := by
        have hdiv : s₁ ∣ n₁ * r ^ e := by
          rcases hsig_n0_dvd_M with ⟨k, hk⟩
          have h1 : g * (n₁ * r ^ e) = g * (s₁ * k) := by
            calc g * (n₁ * r ^ e) = (g * n₁) * r ^ e := by ac_rfl
              _ = n₀ * r ^ e := by rw [← hn1_eq]
              _ = sigma n₀ * k := hk
              _ = (g * s₁) * k := by rw [hs1_eq]
              _ = g * (s₁ * k) := by ac_rfl
          exact ⟨k, Nat.mul_left_cancel hg_pos h1⟩
        exact Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.symm hcop_n1s1) hdiv
      rcases (dvd_prime_pow_iff hr_prime e s₁).mp hs1_dvd_re with ⟨a, ha_le, hs1_eq_ra⟩
      have hra_le_v : r ^ a ≤ v := by
        have hd : r ^ a ∣ v := Nat.dvd_trans ⟨g, by rw [hs1_eq, hs1_eq_ra, Nat.mul_comm]⟩ hsig_n0_dvd_v
        exact Nat.le_of_dvd hv_pos hd
      -- Step 3: Exact identity sigmaPow r e * sigma S = 2 * n₁ * r^(e - a) * S!
      have hbal : sigmaPow r e * sigma S = 2 * n₁ * r ^ (e - a) * S := by
        have h1 : (g * r ^ a) * (sigmaPow r e * sigma S) = (g * r ^ a) * (2 * n₁ * r ^ (e - a) * S) := by
          have hs0 : sigma n₀ = g * r ^ a := by rw [hs1_eq, hs1_eq_ra]
          have hn0 : n₀ = g * n₁ := hn1_eq
          calc (g * r ^ a) * (sigmaPow r e * sigma S)
              = (sigma n₀ * sigmaPow r e) * sigma S := by rw [hs0]; ac_rfl
            _ = sigma M * sigma S := by
                rw [hM_eq, sigma_mul_coprime hn₀_pos hre_pos hcop_n0r, sigma_prime_pow hr_prime e]
            _ = 2 * (M * S) := hsig_N
            _ = 2 * ((g * n₁) * r ^ e * S) := by rw [hM_eq, ← hn0]
            _ = (g * r ^ a) * (2 * n₁ * r ^ (e - a) * S) := by
                have hexp : r ^ e = r ^ a * r ^ (e - a) := by
                  rw [← Nat.pow_add, Nat.add_sub_cancel' ha_le]
                rw [hexp]; ac_rfl
        exact Nat.mul_left_cancel (Nat.mul_pos hg_pos (Nat.pow_pos (by omega))) h1
      have hS_lt_sigS : S < sigma S := sigma_gt_self hS
      have hsig_lt_2n1 : sigmaPow r e < 2 * n₁ * r ^ (e - a) := by
        have hmul : sigmaPow r e * S < 2 * n₁ * r ^ (e - a) * S := by
          calc sigmaPow r e * S < sigmaPow r e * sigma S :=
                Nat.mul_lt_mul_of_pos_left hS_lt_sigS (sigmaPow_pos r e)
            _ = 2 * n₁ * r ^ (e - a) * S := hbal
        exact Nat.lt_of_mul_lt_mul_right hmul
      let T := 2 * n₁ * r ^ (e - a) - sigmaPow r e
      have hT_pos : 1 ≤ T := by omega
      have hT_S : T * S = sigmaPow r e * (sigma S - S) := by
        have h1 : T * S + sigmaPow r e * S = 2 * n₁ * r ^ (e - a) * S := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        have h2 : sigmaPow r e * (sigma S - S) + sigmaPow r e * S = sigmaPow r e * sigma S := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        omega
      -- Congruence bound: r^(e - a) < 2 * T!
      have hrea_lt_2T : r ^ (e - a) < 2 * T := by
        by_cases hae : a = e
        · subst hae; simp; omega
        · have halt : a < e := by omega
          have hsp := sigmaPow_split r e a halt
          -- T + sigmaPow r (e - a - 1) = (2 * n₁ - sigmaPow r a) * r^(e - a)
          have hdiv : r ^ (e - a) ∣ T + sigmaPow r (e - a - 1) := by
            have hle_a : sigmaPow r a ≤ 2 * n₁ := by
              have h1 : r ^ (e - a) * sigmaPow r a < r ^ (e - a) * (2 * n₁) := by
                have := sigmaPow_pos r (e - a - 1)
                have h2 : r ^ (e - a) * sigmaPow r a < sigmaPow r e := by omega
                have h3 : 2 * n₁ * r ^ (e - a) = r ^ (e - a) * (2 * n₁) := by ac_rfl
                omega
              exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left h1)
            refine ⟨2 * n₁ - sigmaPow r a, ?_⟩
            have h1 : r ^ (e - a) * (2 * n₁ - sigmaPow r a) + r ^ (e - a) * sigmaPow r a =
                2 * n₁ * r ^ (e - a) := by
              rw [← Nat.mul_add, Nat.sub_add_cancel hle_a, Nat.mul_comm]
            have h2 : T + sigmaPow r e = 2 * n₁ * r ^ (e - a) := Nat.sub_add_cancel (by omega)
            omega
          rcases hdiv with ⟨k, hk⟩
          have hk_pos : 1 ≤ k := by
            rcases Nat.eq_zero_or_pos k with rfl | h; (· simp at hk; omega); exact h
          have hge : r ^ (e - a) ≤ T + sigmaPow r (e - a - 1) := by
            rw [hk]
            calc r ^ (e - a) = r ^ (e - a) * 1 := (Nat.mul_one _).symm
              _ ≤ r ^ (e - a) * k := Nat.mul_le_mul_left _ hk_pos
          have h2sig : 2 * sigmaPow r (e - a - 1) < r ^ (e - a) := by
            have hpred := sigmaPow_mul_pred r (e - a - 1) (by omega)
            have hexp : (e - a - 1) + 1 = e - a := by omega
            rw [hexp] at hpred
            have hle2 : 2 * sigmaPow r (e - a - 1) ≤ (r - 1) * sigmaPow r (e - a - 1) :=
              Nat.mul_le_mul_right _ (by omega)
            omega
          omega
      -- Combine r^(e - a) < 2 * T with 2 * sigmaPow r e < 3 * r^e => S < 3 * v * (sigma S - S)!
      have hS_gap : S < 3 * v * (sigma S - S) := by
        have h1 : r ^ (e - a) * S < 2 * T * S := Nat.mul_lt_mul_of_pos_right hrea_lt_2T hS_pos
        have h2 : 2 * T * S = 2 * sigmaPow r e * (sigma S - S) := by
          calc 2 * T * S = 2 * (T * S) := by ac_rfl
            _ = 2 * (sigmaPow r e * (sigma S - S)) := by rw [hT_S]
            _ = 2 * sigmaPow r e * (sigma S - S) := by ac_rfl
        have h3 : 2 * sigmaPow r e * (sigma S - S) < 3 * r ^ e * (sigma S - S) :=
          Nat.mul_lt_mul_of_pos_right (two_mul_sigmaPow_lt hr3) (by omega)
        have h4 : r ^ e * S < r ^ e * (3 * r ^ a * (sigma S - S)) := by
          have hexp : r ^ e = r ^ a * r ^ (e - a) := by rw [← Nat.pow_add, Nat.add_sub_cancel' ha_le]
          calc r ^ e * S = r ^ a * (r ^ (e - a) * S) := by rw [hexp]; ac_rfl
            _ < r ^ a * (3 * r ^ e * (sigma S - S)) :=
                Nat.mul_lt_mul_of_pos_left (Nat.lt_trans (h2 ▸ h1) h3) (Nat.pow_pos (by omega))
            _ = r ^ e * (3 * r ^ a * (sigma S - S)) := by ac_rfl
        have h5 : S < 3 * r ^ a * (sigma S - S) := Nat.lt_of_mul_lt_mul_left h4
        exact Nat.lt_of_lt_of_le h5 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hra_le_v))
      -- Step 4: Bernoulli inequality gives R < 4 * j * v!
      have hR_lt_4jv : R < 4 * j * v := by
        by_cases hRj : R ≤ j
        · calc R ≤ j := hRj
            _ = 1 * j * 1 := by omega
            _ < 4 * j * v := by
              have : 1 ≤ j * v := Nat.mul_pos (by omega) hv_pos
              calc 1 * j * 1 = j := by omega
                _ ≤ j * v := Nat.le_mul_of_pos_right j hv_pos
                _ < 4 * (j * v) := by omega
                _ = 4 * j * v := by ac_rfl
        · have hj_lt_R : j < R := by omega
          have hbern := bernoulli_nat hj hj_lt_R
          have h1 : sigma S * ((R - j) * R ^ (j - 1)) < S * R ^ j :=
            Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hbern) hS_rat
          have h2 : R ^ (j - 1) * (sigma S * (R - j)) < R ^ (j - 1) * (S * R) := by
            have hRj_pow : R ^ j = R ^ (j - 1) * R := by
              have hjeq : j = (j - 1) + 1 := by omega
              calc R ^ j = R ^ ((j - 1) + 1) := congrArg (R ^ ·) hjeq
                _ = R ^ (j - 1) * R := Nat.pow_succ R (j - 1)
            calc R ^ (j - 1) * (sigma S * (R - j)) = sigma S * ((R - j) * R ^ (j - 1)) := by ac_rfl
              _ < S * R ^ j := h1
              _ = R ^ (j - 1) * (S * R) := by rw [hRj_pow]; ac_rfl
          have h3 : sigma S * (R - j) < S * R := Nat.lt_of_mul_lt_mul_left h2
          have h4 : (sigma S - S) * (R - j) < S * j := by
            have ha : (sigma S - S) * (R - j) + S * (R - j) = sigma S * (R - j) := by
              rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
            have hb : S * (R - j) + S * j = S * R := by
              rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
            omega
          have h5 : S * (R - j) < S * (3 * j * v) := by
            calc S * (R - j) < (3 * v * (sigma S - S)) * (R - j) :=
                  Nat.mul_lt_mul_of_pos_right hS_gap (by omega)
              _ = 3 * v * ((sigma S - S) * (R - j)) := by ac_rfl
              _ < 3 * v * (S * j) := Nat.mul_lt_mul_of_pos_left h4 (by omega)
              _ = S * (3 * j * v) := by ac_rfl
          have h6 : R - j < 3 * j * v := Nat.lt_of_mul_lt_mul_left h5
          have hj_le : j ≤ j * v := Nat.le_mul_of_pos_right j hv_pos
          have h4jv : 4 * j * v = 3 * j * v + j * v := by grind
          omega
      -- Step 5: Combine R < 4 * j * v with v * R^(2*j) < 2 * N!
      have hvR2j : v * R ^ (2 * j) < 2 * N := by
        have hvR_2M : v * R < 2 * M := by
          calc v * R ≤ v * D := Nat.mul_le_mul_left v hP_ge_R
            _ = sigma M := hsigM_vD.symm
            _ < 2 * M := hsigM_lt_2M
        have hRpow : R ^ (2 * j) = R * R ^ (2 * j - 1) := by
          have hexp : 2 * j = (2 * j - 1) + 1 := by omega
          calc R ^ (2 * j) = R ^ ((2 * j - 1) + 1) := congrArg (R ^ ·) hexp
            _ = R ^ (2 * j - 1) * R := Nat.pow_succ R (2 * j - 1)
            _ = R * R ^ (2 * j - 1) := Nat.mul_comm _ _
        calc v * R ^ (2 * j) = (v * R) * R ^ (2 * j - 1) := by rw [hRpow]; ac_rfl
          _ < (2 * M) * S := Nat.mul_lt_mul_of_lt_of_le hvR_2M hS_lb hS_pos
          _ = 2 * N := by rw [hfac]; ac_rfl
      have hmul : v * R ^ (2 * j + 1) < v * (8 * j * N) := by
        calc v * R ^ (2 * j + 1) = R * (v * R ^ (2 * j)) := by rw [Nat.pow_succ]; ac_rfl
          _ < (4 * j * v) * (2 * N) := Nat.mul_lt_mul_of_lt_of_lt hR_lt_4jv hvR2j
          _ = v * (8 * j * N) := by ac_rfl
      exact Nat.lt_of_mul_lt_mul_left hmul
    · -- Case C1: R^2 ≤ D => R^2 < 2 * M => R^(2*j + 1) < 2 * N < 8 * j * N!
      have hR2_2M : R ^ 2 < 2 * M := by
        calc R ^ 2 ≤ D := hR2_le_D
          _ = 1 * D := (Nat.one_mul D).symm
          _ ≤ v * D := Nat.mul_le_mul_right D hv_pos
          _ = sigma M := hsigM_vD.symm
          _ < 2 * M := hsigM_lt_2M
      have hexp : 2 * j + 1 = (2 * j - 1) + 2 := by omega
      calc R ^ (2 * j + 1) = R ^ 2 * R ^ (2 * j - 1) := by rw [hexp, Nat.pow_add, Nat.mul_comm]
        _ < (2 * M) * S := Nat.mul_lt_mul_of_lt_of_le hR2_2M hS_lb hS_pos
        _ = 2 * N := by rw [hfac]; ac_rfl
        _ < 8 * j * N := by
          have : 1 ≤ j * N := Nat.mul_pos (by omega) hperf.1
          have : 2 * N ≤ 2 * (j * N) := by
            calc 2 * N = 2 * (1 * N) := by omega
              _ ≤ 2 * (j * N) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right N hj)
          have h8 : 8 * j * N = 8 * (j * N) := by ac_rfl
          omega

/-- Corollary: `8 * j < 2^(2 * j + 1)` for all `j ≥ 2`, giving `P_j(N) < 2 * N^(1/(2*j + 1))`. -/
theorem linear_coeff_lt_two_pow {j : Nat} (hj : 2 ≤ j) : 8 * j < 2 ^ (2 * j + 1) := by
  induction j with
  | zero => omega
  | succ k ih =>
    by_cases h2 : k < 2
    · have hk1 : k = 1 := by omega
      subst hk1; decide
    · have hih := ih (by omega)
      have hpow : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by
        have : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
        rw [this, Nat.pow_add]; ac_rfl
      rw [hpow]; omega

/-- **Unconditional Upgraded Theorem 1.3 (all `1 ≤ j < ω(N)`):**
    For every odd perfect number `N` and every integer `j` with `1 ≤ j < ω(N)`,
      `P_j(N)^(2*j + 1) < 8 * j * N`. -/
theorem theorem_1_3_linear_jth_largest_prime {N j : Nat} (hperf : IsOddPerfect N)
    (hj : 1 ≤ j) (hj_lt : j < omega N) :
    kthLargestPrime N j ^ (2 * j + 1) < 8 * j * N := by
  have ⟨hR3, hM, hS, hfac, hcop, hS_ge, _, hS_rat, hS_lb⟩ := split_top_j hperf hj hj_lt
  let L := primeFactors N
  let k := L.length
  let L_lo := L.take (k - j)
  let L_hi := L.drop (k - j)
  let M := blockProd N L_lo
  let S := blockProd N L_hi
  let R := kthLargestPrime N j
  have hkj : j < k := hj_lt
  change 1 < M at hM
  change 1 < S at hS
  change N = M * S at hfac
  change Nat.gcd M S = 1 at hcop
  have hsplit : L_lo ++ L_hi = L := List.take_append_drop (k - j) L
  have hinc : StrictlyInc L := strictlyInc_primeFactors N
  have hL_all : ∀ p ∈ L, IsPrime p ∧ p ∣ N := fun p hp => (mem_primeFactors_iff hperf.1).mp hp
  have hlo_sub : ∀ p ∈ L_lo, p ∈ L := fun p hp => hsplit ▸ List.mem_append_left L_hi hp
  have hhi_sub : ∀ p ∈ L_hi, p ∈ L := fun p hp => hsplit ▸ List.mem_append_right L_lo hp
  have hlen_hi : L_hi.length = j := by simp [L_hi, k]; omega
  -- Either q ∉ L_hi (giving R^(2*j) ≤ S) or q ∈ L_hi (giving M an odd square!).
  have hS_case : R ^ (2 * j) ≤ S ∨ (R ^ (2 * j - 1) ≤ S ∧ ∀ p ∈ primeFactors M, vp p M % 2 = 0) := by
    rcases euler_odd_perfect hperf with ⟨q, hq_mem, _, hvq4, heuler_rest⟩
    by_cases hq_hi : q ∈ L_hi
    · right
      refine ⟨hS_lb, fun p hp => ?_⟩
      have ⟨hpr, hpd⟩ := (mem_primeFactors_iff (by omega : 0 < M)).mp hp
      have hp_lo : p ∈ L_lo :=
        (prime_dvd_blockProd_iff hpr hperf.1 (fun r hr => hL_all r (hlo_sub r hr))).mp hpd
      have hp_ne_q : p ≠ q := by
        intro heq; subst heq
        have hlt := strictlyInc_append_lt (hsplit.symm ▸ hinc) hp_lo hq_hi
        omega
      have hvN_ev : vp p N % 2 = 0 := (heuler_rest p (hlo_sub p hp_lo) hp_ne_q).2
      -- vp p M = vp p N since gcd M S = 1 and N = M * S
      have hp_nd_S : ¬ p ∣ S := by
        intro hpS
        have : p ∣ Nat.gcd M S := Nat.dvd_gcd hpd hpS
        rw [hcop] at this
        have := Nat.le_of_dvd (by decide : 0 < 1) this; have := hpr.1; omega
      rcases extract_prime_pow hpr (by omega : 0 < M) hpd with ⟨e, M', _, hM', hMfac, _, hnd'⟩
      have h1 : vp p M = e := by rw [hMfac]; exact vp_of_exact_pow hpr hM' hnd'
      have h2 : vp p N = e := by
        have hNfac : N = p ^ e * (M' * S) := by rw [hfac, hMfac]; ac_rfl
        have hnd2 : ¬ p ∣ M' * S := by
          intro hd; rcases prime_dvd_mul hpr hd with h | h; (· exact hnd' h); exact hp_nd_S h
        rw [hNfac]; exact vp_of_exact_pow hpr (Nat.mul_pos hM' (by omega)) hnd2
      omega
    · left
      -- Since q ∉ L_hi, every prime p ∈ L_hi has vp p N ≥ 2, so R^(2*j) ≤ S!
      have hgen : ∀ l : List Nat, (∀ p ∈ l, p ∈ L ∧ p ≠ q ∧ R ≤ p) →
          R ^ (2 * l.length) ≤ blockProd N l := by
        intro l; induction l with
        | nil => intro _; simp [blockProd]
        | cons a tl ih =>
          intro hall
          have ⟨ha_mem, ha_neq, ha_geR⟩ := hall a (List.Mem.head tl)
          have ha_ev : 2 ≤ vp a N := (heuler_rest a ha_mem ha_neq).1
          have ha_pow : R ^ 2 ≤ a ^ vp a N :=
            Nat.le_trans (Nat.pow_le_pow_left ha_geR 2) (Nat.pow_le_pow_right (by omega) ha_ev)
          simp only [blockProd, List.length_cons]
          have hexp : 2 * (tl.length + 1) = 2 + 2 * tl.length := by omega
          rw [hexp, Nat.pow_add]
          exact Nat.mul_le_mul ha_pow (ih (fun r hr => hall r (List.Mem.tail a hr)))
      have hres := hgen L_hi (fun p hp =>
        ⟨hhi_sub p hp, fun heq => hq_hi (heq ▸ hp),
          hS_ge p (hL_all p (hhi_sub p hp)).1
            ((prime_dvd_blockProd_iff (hL_all p (hhi_sub p hp)).1 hperf.1
              (fun r hr => hL_all r (hhi_sub r hr))).mpr hp)⟩)
      rwa [hlen_hi] at hres
  exact jth_largest_prime_linear_bound hperf hj hR3 hM hS hfac hcop hS_ge hS_rat hS_case

/-- **Completely Unconditional Third-Largest Prime Bound (`j = 3`):**
    `P_3(N)^7 < 24 * N` for EVERY odd perfect number `N` (no `omega N ≥ 4` hypothesis needed!). -/
theorem theorem_1_3_third_largest_linear {N : Nat} (hperf : IsOddPerfect N) :
    kthLargestPrime N 3 ^ 7 < 24 * N := by
  have h4 := omega_ge_four hperf
  have := theorem_1_3_linear_jth_largest_prime hperf (by decide : 1 ≤ 3) (by omega)
  simpa using this

/-- **Unconditional Fourth-Largest Prime Bound (`j = 4`):**
    `P_4(N)^9 < 32 * N` whenever `ω(N) ≥ 5`. -/
theorem theorem_1_3_fourth_largest_linear {N : Nat} (hperf : IsOddPerfect N) (h5 : 5 ≤ omega N) :
    kthLargestPrime N 4 ^ 9 < 32 * N := by
  have := theorem_1_3_linear_jth_largest_prime hperf (by decide : 1 ≤ 4) (by omega)
  simpa using this

/-! =========================================================================
    PART 3: THREE-PRIME PRODUCT BOUND `(P_1 * P_2 * P_3)^25 < 5^25 * N^14`
    ========================================================================= -/

/-- Exact 75th-power bottleneck constant `C3_75 = 192^15 * 81^5 * C2_sharp / 16^5`
    (`C3_75^(1/75) = 4.8038... < 5`). -/
def C3_75_sharp : Nat := 192 ^ 15 * 81 ^ 5 * C2_sharp / 16 ^ 5

theorem C3_75_sharp_lt_five_pow : C3_75_sharp < 5 ^ 75 := by decide

/-- Helper: `x ^ 3 < y ^ 3 → x < y`. -/
private theorem lt_of_pow_lt_pow {x y k : Nat} (h : x ^ k < y ^ k) : x < y := by
  by_cases hlt : x < y
  · exact hlt
  · exfalso
    have hge : y ^ k ≤ x ^ k := Nat.pow_le_pow_left (by omega) k
    omega

set_option exponentiation.threshold 512 in
/-- Helper: `T^2 < 2 * N → T^25 < 5^25 * N^14` (for `N ≥ 1`). -/
private theorem t25_of_t2_lt_2N {T N : Nat} (hN : 1 ≤ N) (h : T ^ 2 < 2 * N) :
    T ^ 25 < 5 ^ 25 * N ^ 14 := by
  have h50 : (T ^ 25) ^ 2 < (5 ^ 25 * N ^ 14) ^ 2 := by
    have h1 := Nat.pow_lt_pow_left h (by decide : 25 ≠ 0)
    rw [← Nat.pow_mul, Nat.mul_pow] at h1
    have hc : 2 ^ 25 < (5 ^ 25) ^ 2 := by decide
    have hNp : N ^ 25 ≤ N ^ 28 := Nat.pow_le_pow_right hN (by decide)
    calc (T ^ 25) ^ 2 = T ^ (2 * 25) := by rw [← Nat.pow_mul]
      _ < 2 ^ 25 * N ^ 25 := h1
      _ < (5 ^ 25) ^ 2 * N ^ 28 := Nat.mul_lt_mul_of_lt_of_le hc hNp (Nat.pow_pos hN)
      _ = (5 ^ 25 * N ^ 14) ^ 2 := by rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
  exact lt_of_pow_lt_pow h50

set_option exponentiation.threshold 512 in
/-- Helper: `T^11 < 192^3 * N^6 → T^25 < 5^25 * N^14` (for `N ≥ 1`). -/
private theorem t25_of_t11_lt {T N : Nat} (hN : 1 ≤ N) (h : T ^ 11 < 192 ^ 3 * N ^ 6) :
    T ^ 25 < 5 ^ 25 * N ^ 14 := by
  have h275 : (T ^ 25) ^ 11 < (5 ^ 25 * N ^ 14) ^ 11 := by
    have h1 := Nat.pow_lt_pow_left h (by decide : 25 ≠ 0)
    rw [← Nat.pow_mul, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h1
    have hc : 192 ^ 75 < (5 ^ 25) ^ 11 := by decide
    have hNp : N ^ 150 ≤ N ^ 154 := Nat.pow_le_pow_right hN (by decide)
    calc (T ^ 25) ^ 11 = T ^ (11 * 25) := by rw [← Nat.pow_mul]
      _ < 192 ^ 75 * N ^ 150 := h1
      _ < (5 ^ 25) ^ 11 * N ^ 154 := Nat.mul_lt_mul_of_lt_of_le hc hNp (Nat.pow_pos hN)
      _ = (5 ^ 25 * N ^ 14) ^ 11 := by rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
  exact lt_of_pow_lt_pow h275

set_option exponentiation.threshold 512 in
/-- Helper: `T^3 < 6 * N * b * D`, `b^21 < 24576 * N^4`, `D^25 < C2_sharp * N^12 → T^25 < 5^25 * N^14`. -/
private theorem t25_of_branch1 {T N b D : Nat} (hN : 1 ≤ N) (hb : 1 ≤ b)
    (hT : T ^ 3 < 6 * N * b * D) (hb21 : b ^ 21 < 24576 * N ^ 4) (hD : D ^ 25 < C2_sharp * N ^ 12) :
    T ^ 25 < 5 ^ 25 * N ^ 14 := by
  have hb5 : b ^ 5 < 16 * N := by
    have h20 : (b ^ 5) ^ 4 < (16 * N) ^ 4 := by
      have h1 : b ^ 20 ≤ b ^ 21 := Nat.pow_le_pow_right hb (by decide)
      have h2 : 24576 < 16 ^ 4 := by decide
      calc (b ^ 5) ^ 4 = b ^ 20 := by rw [← Nat.pow_mul]
        _ ≤ b ^ 21 := h1
        _ < 24576 * N ^ 4 := hb21
        _ < 16 ^ 4 * N ^ 4 := Nat.mul_lt_mul_of_pos_right h2 (Nat.pow_pos hN)
        _ = (16 * N) ^ 4 := by rw [Nat.mul_pow]
    exact lt_of_pow_lt_pow h20
  have hD4 : D ^ 25 < 4 ^ 25 * N ^ 12 :=
    Nat.lt_trans hD (Nat.mul_lt_mul_of_pos_right C2_sharp_lt_four_pow (Nat.pow_pos hN))
  have h75 : (T ^ 25) ^ 3 < (5 ^ 25 * N ^ 14) ^ 3 := by
    have h1 := Nat.pow_lt_pow_left hT (by decide : 25 ≠ 0)
    have h2 := Nat.pow_lt_pow_left hb5 (by decide : 5 ≠ 0)
    rw [← Nat.pow_mul] at h1 h2
    have hRHS : (6 * N * b * D) ^ 25 = 6 ^ 25 * N ^ 25 * b ^ 25 * D ^ 25 := by
      simp only [Nat.mul_pow]
    rw [hRHS] at h1
    have hbound : 6 ^ 25 * N ^ 25 * b ^ 25 * D ^ 25 < (6 ^ 25 * 16 ^ 5 * 4 ^ 25) * N ^ 42 := by
      have hm1 : b ^ 25 * D ^ 25 < ((16 * N) ^ 5) * (4 ^ 25 * N ^ 12) :=
        Nat.mul_lt_mul_of_lt_of_lt h2 hD4
      calc 6 ^ 25 * N ^ 25 * b ^ 25 * D ^ 25
          = (6 ^ 25 * N ^ 25) * (b ^ 25 * D ^ 25) := by ac_rfl
        _ < (6 ^ 25 * N ^ 25) * (((16 * N) ^ 5) * (4 ^ 25 * N ^ 12)) :=
            Nat.mul_lt_mul_of_pos_left hm1 (Nat.mul_pos (by decide) (Nat.pow_pos hN))
        _ = (6 ^ 25 * 16 ^ 5 * 4 ^ 25) * N ^ 42 := by
            rw [Nat.mul_pow]
            have hN42 : N ^ 42 = N ^ 25 * N ^ 5 * N ^ 12 := by rw [← Nat.pow_add, ← Nat.pow_add]
            rw [hN42]; ac_rfl
    have hc : 6 ^ 25 * 16 ^ 5 * 4 ^ 25 < (5 ^ 25) ^ 3 := by decide
    calc (T ^ 25) ^ 3 = T ^ (3 * 25) := by rw [← Nat.pow_mul]
      _ < (6 ^ 25 * 16 ^ 5 * 4 ^ 25) * N ^ 42 := Nat.lt_trans h1 hbound
      _ < (5 ^ 25) ^ 3 * N ^ 42 := Nat.mul_lt_mul_of_pos_right hc (Nat.pow_pos hN)
      _ = (5 ^ 25 * N ^ 14) ^ 3 := by rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
  exact lt_of_pow_lt_pow h75

set_option exponentiation.threshold 512 in
/-- Helper: `T^5 < 6 * N * c * D^3`, `c^3 < 3 * N`, `D^25 < C2_sharp * N^12 → T^25 < 5^25 * N^14`. -/
private theorem t25_of_branch2 {T N c D : Nat} (hN : 1 ≤ N)
    (hT : T ^ 5 < 6 * N * c * D ^ 3) (hc3 : c ^ 3 < 3 * N) (hD : D ^ 25 < C2_sharp * N ^ 12) :
    T ^ 25 < 5 ^ 25 * N ^ 14 := by
  have hD4 : D ^ 25 < 4 ^ 25 * N ^ 12 :=
    Nat.lt_trans hD (Nat.mul_lt_mul_of_pos_right C2_sharp_lt_four_pow (Nat.pow_pos hN))
  have h375 : (T ^ 25) ^ 15 < (5 ^ 25 * N ^ 14) ^ 15 := by
    have h1 := Nat.pow_lt_pow_left hT (by decide : 75 ≠ 0)
    have h2 := Nat.pow_lt_pow_left hc3 (by decide : 25 ≠ 0)
    have h3 := Nat.pow_lt_pow_left hD4 (by decide : 9 ≠ 0)
    rw [← Nat.pow_mul] at h1 h2 h3
    have hRHS : (6 * N * c * D ^ 3) ^ 75 = (6 ^ 75 * N ^ 75) * (c ^ 75 * D ^ 225) := by
      simp only [Nat.mul_pow, ← Nat.pow_mul]; ac_rfl
    rw [hRHS] at h1
    have h23 : c ^ 75 * D ^ 225 < (3 ^ 25 * 4 ^ 225) * N ^ 133 := by
      have hm := Nat.mul_lt_mul_of_lt_of_lt h2 h3
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hm
      have hN133 : N ^ 133 = N ^ 25 * N ^ 108 := by rw [← Nat.pow_add]
      calc c ^ 75 * D ^ 225 < (3 ^ 25 * N ^ 25) * (4 ^ 225 * N ^ 108) := hm
        _ = (3 ^ 25 * 4 ^ 225) * N ^ 133 := by rw [hN133]; ac_rfl
    have hbound : (6 ^ 75 * N ^ 75) * (c ^ 75 * D ^ 225) < (6 ^ 75 * 3 ^ 25 * 4 ^ 225) * N ^ 208 := by
      have hN208 : N ^ 208 = N ^ 75 * N ^ 133 := by rw [← Nat.pow_add]
      calc (6 ^ 75 * N ^ 75) * (c ^ 75 * D ^ 225)
          < (6 ^ 75 * N ^ 75) * ((3 ^ 25 * 4 ^ 225) * N ^ 133) :=
            Nat.mul_lt_mul_of_pos_left h23 (Nat.mul_pos (by decide) (Nat.pow_pos hN))
        _ = (6 ^ 75 * 3 ^ 25 * 4 ^ 225) * N ^ 208 := by rw [hN208]; ac_rfl
    have hc : 6 ^ 75 * 3 ^ 25 * 4 ^ 225 < (5 ^ 25) ^ 15 := by decide
    have hNp : N ^ 208 ≤ N ^ 210 := Nat.pow_le_pow_right hN (by decide)
    calc (T ^ 25) ^ 15 = T ^ (5 * 75) := by rw [← Nat.pow_mul]
      _ < (6 ^ 75 * 3 ^ 25 * 4 ^ 225) * N ^ 208 := Nat.lt_trans h1 hbound
      _ < (5 ^ 25) ^ 15 * N ^ 210 := Nat.mul_lt_mul_of_lt_of_le hc hNp (Nat.pow_pos hN)
      _ = (5 ^ 25 * N ^ 14) ^ 15 := by rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
  exact lt_of_pow_lt_pow h375

set_option exponentiation.threshold 512 in
/-- Helper: Branch 3b elimination `a^5 * b^6 * c^2 < 192 * N^2`, `2 * c < 3 * b^2`,
    `(b * c)^25 < C2_sharp * N^12 → (a * b * c)^25 < 5^25 * N^14`. -/
private theorem t25_of_branch3b {a b c N : Nat} (hN : 1 ≤ N) (hb : 1 ≤ b) (hc_pos : 1 ≤ c)
    (h1 : a ^ 5 * b ^ 6 * c ^ 2 < 192 * N ^ 2)
    (h2 : 2 * c < 3 * b ^ 2)
    (hD : (b * c) ^ 25 < C2_sharp * N ^ 12) :
    (a * b * c) ^ 25 < 5 ^ 25 * N ^ 14 := by
  have h15 : 16 * (a * b * c) ^ 15 < 192 ^ 3 * 81 * N ^ 6 * (b * c) ^ 5 := by
    have hp1 := Nat.pow_lt_pow_left h1 (by decide : 3 ≠ 0)
    have hp2 := Nat.pow_lt_pow_left h2 (by decide : 4 ≠ 0)
    have hmul := Nat.mul_lt_mul_of_lt_of_lt hp1 hp2
    have hmulD := Nat.mul_lt_mul_of_pos_right hmul (Nat.pow_pos (Nat.mul_pos hb hc_pos) : 0 < (b * c) ^ 5)
    have hL : (a ^ 5 * b ^ 6 * c ^ 2) ^ 3 * (2 * c) ^ 4 * (b * c) ^ 5 =
        b ^ 8 * (16 * (a * b * c) ^ 15) := by
      simp only [Nat.mul_pow, ← Nat.pow_mul]
      have h24 : 2 ^ 4 = 16 := by decide
      have hb_exp : b ^ 18 * b ^ 5 = b ^ 8 * b ^ 15 := by rw [← Nat.pow_add, ← Nat.pow_add]
      have hc_exp : c ^ 6 * c ^ 4 * c ^ 5 = c ^ 15 := by rw [← Nat.pow_add, ← Nat.pow_add]
      rw [h24]
      calc a ^ 15 * b ^ 18 * c ^ 6 * (16 * c ^ 4) * (b ^ 5 * c ^ 5)
          = 16 * a ^ 15 * (b ^ 18 * b ^ 5) * (c ^ 6 * c ^ 4 * c ^ 5) := by ac_rfl
        _ = 16 * a ^ 15 * (b ^ 8 * b ^ 15) * c ^ 15 := by rw [hb_exp, hc_exp]
        _ = b ^ 8 * (16 * (a ^ 15 * b ^ 15 * c ^ 15)) := by ac_rfl
    have hR : (192 * N ^ 2) ^ 3 * (3 * b ^ 2) ^ 4 * (b * c) ^ 5 =
        b ^ 8 * (192 ^ 3 * 81 * N ^ 6 * (b * c) ^ 5) := by
      have h34 : 3 ^ 4 = 81 := by decide
      calc (192 * N ^ 2) ^ 3 * (3 * b ^ 2) ^ 4 * (b * c) ^ 5
          = (192 ^ 3 * N ^ 6) * (3 ^ 4 * b ^ 8) * (b * c) ^ 5 := by
            rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
        _ = b ^ 8 * (192 ^ 3 * 81 * N ^ 6 * (b * c) ^ 5) := by rw [h34]; ac_rfl
    rw [hL, hR] at hmulD
    exact Nat.lt_of_mul_lt_mul_left hmulD
  have h75 : ((a * b * c) ^ 25) ^ 3 < (5 ^ 25 * N ^ 14) ^ 3 := by
    have h5 := Nat.pow_lt_pow_left h15 (by decide : 5 ≠ 0)
    have h5' : 16 ^ 5 * (a * b * c) ^ 75 < 192 ^ 15 * 81 ^ 5 * N ^ 30 * (b * c) ^ 25 := by
      have hL5 : (16 * (a * b * c) ^ 15) ^ 5 = 16 ^ 5 * (a * b * c) ^ 75 := by
        rw [Nat.mul_pow, ← Nat.pow_mul]
      have hR5 : (192 ^ 3 * 81 * N ^ 6 * (b * c) ^ 5) ^ 5 =
          192 ^ 15 * 81 ^ 5 * N ^ 30 * (b * c) ^ 25 := by
        calc (192 ^ 3 * 81 * N ^ 6 * (b * c) ^ 5) ^ 5
            = (192 ^ 3 * 81 * N ^ 6) ^ 5 * ((b * c) ^ 5) ^ 5 := Nat.mul_pow _ _ 5
          _ = ((192 ^ 3 * 81) ^ 5 * (N ^ 6) ^ 5) * (b * c) ^ 25 := by
              rw [Nat.mul_pow, ← Nat.pow_mul (b * c) 5 5]
          _ = (((192 ^ 3) ^ 5 * 81 ^ 5) * N ^ 30) * (b * c) ^ 25 := by
              rw [Nat.mul_pow, ← Nat.pow_mul N 6 5]
          _ = 192 ^ 15 * 81 ^ 5 * N ^ 30 * (b * c) ^ 25 := by rw [← Nat.pow_mul 192 3 5]
      rwa [hL5, hR5] at h5
    have hbound : 192 ^ 15 * 81 ^ 5 * N ^ 30 * (b * c) ^ 25 <
        (192 ^ 15 * 81 ^ 5 * C2_sharp) * N ^ 42 := by
      have hN42 : N ^ 42 = N ^ 30 * N ^ 12 := by rw [← Nat.pow_add]
      calc 192 ^ 15 * 81 ^ 5 * N ^ 30 * (b * c) ^ 25
          < 192 ^ 15 * 81 ^ 5 * N ^ 30 * (C2_sharp * N ^ 12) :=
            Nat.mul_lt_mul_of_pos_left hD (Nat.mul_pos (by decide) (Nat.pow_pos hN))
        _ = (192 ^ 15 * 81 ^ 5 * C2_sharp) * N ^ 42 := by rw [hN42]; ac_rfl
    have hc : 192 ^ 15 * 81 ^ 5 * C2_sharp < 16 ^ 5 * (5 ^ 25) ^ 3 := by decide
    have h16 : 16 ^ 5 * ((a * b * c) ^ 25) ^ 3 < 16 ^ 5 * (5 ^ 25 * N ^ 14) ^ 3 := by
      have hN42' : (N ^ 14) ^ 3 = N ^ 42 := by rw [← Nat.pow_mul]
      calc 16 ^ 5 * ((a * b * c) ^ 25) ^ 3
          = 16 ^ 5 * (a * b * c) ^ 75 := by rw [← Nat.pow_mul]
        _ < (192 ^ 15 * 81 ^ 5 * C2_sharp) * N ^ 42 := Nat.lt_trans h5' hbound
        _ < (16 ^ 5 * (5 ^ 25) ^ 3) * N ^ 42 := Nat.mul_lt_mul_of_pos_right hc (Nat.pow_pos hN)
        _ = 16 ^ 5 * (5 ^ 25 * N ^ 14) ^ 3 := by rw [Nat.mul_pow, hN42']; ac_rfl
    exact Nat.lt_of_mul_lt_mul_left h16
  exact lt_of_pow_lt_pow h75

/-- **Unconditional Theorem 1.4 (Three-Prime Product Bound):**
    For EVERY odd perfect number `N`,
      `(P_1(N) * P_2(N) * P_3(N))^25 < 5^25 * N^14`
    (i.e. `P_1(N) * P_2(N) * P_3(N) < 5 * N^(14/25)`, improving Bibby–Vyncke–Zelinsky's
    `(2N)^(3/5)` by `1/25`). -/
theorem theorem_1_4_top_three_product {N : Nat} (hperf : IsOddPerfect N) :
    (kthLargestPrime N 1 * kthLargestPrime N 2 * kthLargestPrime N 3) ^ 25 < 5 ^ 25 * N ^ 14 := by
  have hk4 : 4 ≤ omega N := omega_ge_four hperf
  have ⟨hP2_21, hD25⟩ := theorems_1_1_and_1_2_unconditional hperf
  let L := primeFactors N
  let k := L.length
  let a := kthLargestPrime N 3
  let b := kthLargestPrime N 2
  let c := kthLargestPrime N 1
  let D := b * c
  let T := a * b * c
  have hT_eq : kthLargestPrime N 1 * kthLargestPrime N 2 * kthLargestPrime N 3 = T := by
    change c * b * a = a * b * c; ac_rfl
  rw [hT_eq]
  have hD_eq : kthLargestPrime N 1 * kthLargestPrime N 2 = D := by
    change c * b = b * c; ac_rfl
  rw [hD_eq] at hD25
  have hk_ge4 : 4 ≤ k := hk4
  have hinc : StrictlyInc L := strictlyInc_primeFactors N
  have hL_all : ∀ p ∈ L, IsPrime p ∧ p ∣ N := fun p hp => (mem_primeFactors_iff hperf.1).mp hp
  have ha_eq : a = L[k - 3]'(by omega) := by
    change (L[k - 3]?).getD 0 = L[k - 3]'(by omega); rw [List.getElem?_eq_getElem (by omega)]; rfl
  have hb_eq : b = L[k - 2]'(by omega) := by
    change (L[k - 2]?).getD 0 = L[k - 2]'(by omega); rw [List.getElem?_eq_getElem (by omega)]; rfl
  have hc_eq : c = L[k - 1]'(by omega) := by
    change (L[k - 1]?).getD 0 = L[k - 1]'(by omega); rw [List.getElem?_eq_getElem (by omega)]; rfl
  have ha_mem : a ∈ L := by rw [ha_eq]; exact List.getElem_mem (by omega)
  have hb_mem : b ∈ L := by rw [hb_eq]; exact List.getElem_mem (by omega)
  have hc_mem : c ∈ L := by rw [hc_eq]; exact List.getElem_mem (by omega)
  have ⟨ha_p, ha_odd, ha3⟩ := odd_prime_of_mem_primeFactors hperf ha_mem
  have ⟨hb_p, hb_odd, hb3⟩ := odd_prime_of_mem_primeFactors hperf hb_mem
  have ⟨hc_p, hc_odd, hc3⟩ := odd_prime_of_mem_primeFactors hperf hc_mem
  have hab : a < b := by rw [ha_eq, hb_eq]; exact strictlyInc_getElem_lt hinc (by omega) (by omega) (by omega)
  have hbc : b < c := by rw [hb_eq, hc_eq]; exact strictlyInc_getElem_lt hinc (by omega) (by omega) (by omega)
  have hc3_3N : c ^ 3 < 3 * N := acquaah_konyagin_unconditional hperf hc_mem
  -- Split L = L_lo3 ++ [a, b, c]:
  let L_lo3 := L.take (k - 3)
  let L_hi3 := L.drop (k - 3)
  have hsplit3 : L_lo3 ++ L_hi3 = L := List.take_append_drop (k - 3) L
  have hhi3_eq : L_hi3 = [a, b, c] := by
    have hlen : L_hi3.length = 3 := by simp [L_hi3, k]; omega
    cases h1 : L_hi3 with
    | nil => simp [h1] at hlen
    | cons x1 t1 =>
      cases h2 : t1 with
      | nil => simp [h1, h2] at hlen
      | cons x2 t2 =>
        cases h3 : t2 with
        | nil => simp [h1, h2, h3] at hlen
        | cons x3 t3 =>
          cases h4 : t3 with
          | cons _ _ => simp [h1, h2, h3, h4] at hlen
          | nil =>
            have hx1 : x1 = L[k - 3]'(by omega) := by
              have : L_hi3[0]'(by rw [h1]; simp) = x1 := by simp [h1]
              rw [← this]; simp [L_hi3]
            have hx2 : x2 = L[k - 2]'(by omega) := by
              have : L_hi3[1]'(by rw [h1, h2]; simp) = x2 := by simp [h1, h2]
              rw [← this]; simp only [L_hi3, List.getElem_drop]; congr 1; omega
            have hx3 : x3 = L[k - 1]'(by omega) := by
              have : L_hi3[2]'(by rw [h1, h2, h3]; simp) = x3 := by simp [h1, h2, h3]
              rw [← this]; simp only [L_hi3, List.getElem_drop]; congr 1; omega
            rw [ha_eq, hb_eq, hc_eq, hx1, hx2, hx3]
  have ⟨_, hM3_gt1, hS3_gt1, hfac3, hcop3, _, _, hS3_rat, _⟩ :=
    split_top_j hperf (by decide : 1 ≤ 3) (by omega : 3 < omega N)
  let M3 := blockProd N L_lo3
  let S3 := blockProd N L_hi3
  change 1 < M3 at hM3_gt1
  change 1 < S3 at hS3_gt1
  change N = M3 * S3 at hfac3
  change Nat.gcd M3 S3 = 1 at hcop3
  change sigma S3 * (a - 1) ^ 3 < S3 * a ^ 3 at hS3_rat
  have hS3_eq : S3 = a ^ vp a N * b ^ vp b N * c ^ vp c N := by
    change blockProd N L_hi3 = _; rw [hhi3_eq]; simp [blockProd]; ac_rfl
  -- Step-0 gap: a < 6 * M3 => a * S3 < 6 * N!
  have haS3_6N : a * S3 < 6 * N := by
    have ha_6M3 : a < 2 * 3 * M3 :=
      abundancy_gap_step0 hperf (by omega) hS3_gt1 (by decide) (by omega) hfac3 hcop3 hS3_rat
    calc a * S3 < (2 * 3 * M3) * S3 := Nat.mul_lt_mul_of_pos_right ha_6M3 (by omega)
      _ = 6 * (M3 * S3) := by ac_rfl
      _ = 6 * N := by rw [← hfac3]
  -- Euler's theorem on the valuations (ea, eb, ec) of (a, b, c):
  rcases euler_odd_perfect hperf with ⟨q, hq_mem, _, hvq4, heuler⟩
  have hea_pos : 1 ≤ vp a N := vp_pos_of_dvd ha_p hperf.1 (hL_all a ha_mem).2
  have heb_pos : 1 ≤ vp b N := vp_pos_of_dvd hb_p hperf.1 (hL_all b hb_mem).2
  have hec_pos : 1 ≤ vp c N := vp_pos_of_dvd hc_p hperf.1 (hL_all c hc_mem).2
  -- Branch 1: c^2 ∣ N (i.e. 2 ≤ vp c N)
  by_cases hec2 : 2 ≤ vp c N
  · -- Euler gives at least one of (a, b) has exponent ≥ 2, so b * S3 ≥ T^2!
    have hbS3_ge_T2 : T ^ 2 ≤ b * S3 := by
      rw [hS3_eq]
      have heab : (2 ≤ vp a N ∧ 1 ≤ vp b N) ∨ (1 ≤ vp a N ∧ 2 ≤ vp b N) := by
        by_cases haq : a = q
        · right; subst haq; exact ⟨hea_pos, (heuler b hb_mem (by omega)).1⟩
        · left; exact ⟨(heuler a ha_mem haq).1, heb_pos⟩
      have hc2 : c ^ 2 ≤ c ^ vp c N := Nat.pow_le_pow_right (by omega) hec2
      rcases heab with ⟨ha2, hb1⟩ | ⟨ha1, hb2⟩
      · have hpa : a ^ 2 ≤ a ^ vp a N := Nat.pow_le_pow_right (by omega) ha2
        have hpb : b ^ 2 ≤ b * b ^ vp b N := by
          calc b ^ 2 = b * b ^ 1 := by simp [Nat.pow_two]
            _ ≤ b * b ^ vp b N := Nat.mul_le_mul_left b (Nat.pow_le_pow_right (by omega) hb1)
        calc T ^ 2 = a ^ 2 * b ^ 2 * c ^ 2 := by simp only [T, Nat.mul_pow]
          _ ≤ a ^ vp a N * (b * b ^ vp b N) * c ^ vp c N :=
              Nat.mul_le_mul (Nat.mul_le_mul hpa hpb) hc2
          _ = b * (a ^ vp a N * b ^ vp b N * c ^ vp c N) := by ac_rfl
      · have hpa : a ^ 2 ≤ b * a ^ vp a N := by
          calc a ^ 2 = a * a ^ 1 := by simp [Nat.pow_two]
            _ ≤ b * a ^ vp a N := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) ha1)
        have hpb : b ^ 2 ≤ b ^ vp b N := Nat.pow_le_pow_right (by omega) hb2
        calc T ^ 2 = a ^ 2 * b ^ 2 * c ^ 2 := by simp only [T, Nat.mul_pow]
          _ ≤ (b * a ^ vp a N) * b ^ vp b N * c ^ vp c N :=
              Nat.mul_le_mul (Nat.mul_le_mul hpa hpb) hc2
          _ = b * (a ^ vp a N * b ^ vp b N * c ^ vp c N) := by ac_rfl
    have hT3 : T ^ 3 < 6 * N * b * D := by
      calc T ^ 3 = T ^ 2 * (a * D) := by
            have : T = a * D := by simp only [T, D]; ac_rfl
            rw [Nat.pow_succ, this]
        _ ≤ (b * S3) * (a * D) := Nat.mul_le_mul_right _ hbS3_ge_T2
        _ = (a * S3) * (b * D) := by ac_rfl
        _ < (6 * N) * (b * D) := Nat.mul_lt_mul_of_pos_right haS3_6N (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega)))
        _ = 6 * N * b * D := by ac_rfl
    exact t25_of_branch1 hperf.1 (by omega) hT3 hP2_21 hD25
  · -- Now vp c N = 1, so c = q is the special prime! Thus a and b have even exponents ≥ 2!
    have hec1 : vp c N = 1 := by omega
    have hcq : c = q := by
      by_cases hne : c = q; (· exact hne)
      have := (heuler c hc_mem hne).1; omega
    subst hcq
    have ⟨hea2, hea_ev⟩ := heuler a ha_mem (by omega)
    have ⟨heb2, heb_ev⟩ := heuler b hb_mem (by omega)
    -- Branch 2: vp a N ≥ 4 or vp b N ≥ 4
    by_cases h4 : 4 ≤ vp a N ∨ 4 ≤ vp b N
    · have hS3_ge : a ^ 4 * b ^ 2 * c ≤ S3 := by
        rw [hS3_eq, hec1, Nat.pow_one]
        rcases h4 with ha4 | hb4
        · exact Nat.mul_le_mul_right c
            (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) ha4) (Nat.pow_le_pow_right (by omega) heb2))
        · have h1 : a ^ 4 * b ^ 2 ≤ a ^ 2 * b ^ 4 := by
            have hab2 : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left (by omega) 2
            have ha4_eq : a ^ 4 = a ^ 2 * a ^ 2 := by rw [← Nat.pow_add]
            calc a ^ 4 * b ^ 2 = (a ^ 2 * b ^ 2) * a ^ 2 := by rw [ha4_eq]; ac_rfl
              _ ≤ (a ^ 2 * b ^ 2) * b ^ 2 := Nat.mul_le_mul_left _ hab2
              _ = a ^ 2 * b ^ 4 := by
                have : b ^ 4 = b ^ 2 * b ^ 2 := by rw [← Nat.pow_add]
                rw [this]; ac_rfl
          have h2 : a ^ 2 * b ^ 4 ≤ a ^ vp a N * b ^ vp b N :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hea2) (Nat.pow_le_pow_right (by omega) hb4)
          exact Nat.mul_le_mul_right c (Nat.le_trans h1 h2)
      have hT5 : T ^ 5 < 6 * N * c * D ^ 3 := by
        calc T ^ 5 = (a * (a ^ 4 * b ^ 2 * c)) * (c * D ^ 3) := by
              simp only [T, D, Nat.mul_pow]
              have ha5 : a ^ 5 = a * a ^ 4 := by rw [Nat.pow_succ, Nat.mul_comm]
              have hb5 : b ^ 5 = b ^ 2 * b ^ 3 := by rw [← Nat.pow_add]
              have hc5 : c ^ 5 = c * c * c ^ 3 := by
                calc c ^ 5 = c ^ 2 * c ^ 3 := by rw [← Nat.pow_add]
                  _ = c * c * c ^ 3 := by rw [Nat.pow_two]
              rw [ha5, hb5, hc5]; ac_rfl
          _ ≤ (a * S3) * (c * D ^ 3) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left a hS3_ge)
          _ < (6 * N) * (c * D ^ 3) :=
              Nat.mul_lt_mul_of_pos_right haS3_6N (Nat.mul_pos (by omega) (Nat.pow_pos (Nat.mul_pos (by omega) (by omega))))
          _ = 6 * N * c * D ^ 3 := by ac_rfl
      exact t25_of_branch2 hperf.1 hT5 hc3_3N hD25
    · -- Remaining case: vp a N = 2, vp b N = 2, vp c N = 1!
      have hea_eq2 : vp a N = 2 := by omega
      have heb_eq2 : vp b N = 2 := by omega
      -- Factor N = M * (b^2 * c) where M = M3 * a^2, gcd(M, b^2 * c) = 1, a^2 ∥ M!
      let M := M3 * a ^ 2
      have hM_pos : 0 < M := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
      have hcop_M3a : Nat.gcd M3 (a ^ 2) = 1 := by
        have h1 : Nat.gcd M3 (a ^ 2 * b ^ 2 * c) = 1 := by
          rw [hS3_eq, hea_eq2, heb_eq2, hec1, Nat.pow_one] at hcop3; exact hcop3
        exact (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_right.mp h1).1).1
      have hcop_M3b : Nat.gcd M3 (b ^ 2) = 1 := by
        have h1 : Nat.gcd M3 (a ^ 2 * b ^ 2 * c) = 1 := by
          rw [hS3_eq, hea_eq2, heb_eq2, hec1, Nat.pow_one] at hcop3; exact hcop3
        exact (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_right.mp h1).1).2
      have hcop_M3c : Nat.gcd M3 c = 1 := by
        have h1 : Nat.gcd M3 (a ^ 2 * b ^ 2 * c) = 1 := by
          rw [hS3_eq, hea_eq2, heb_eq2, hec1, Nat.pow_one] at hcop3; exact hcop3
        exact (Nat.coprime_mul_iff_right.mp h1).2
      have hcop_ab : Nat.gcd (a ^ 2) (b ^ 2) = 1 :=
        Nat.Coprime.pow_left 2 (Nat.Coprime.pow_right 2 (prime_coprime_of_ne ha_p hb_p (by omega)))
      have hcop_ac : Nat.gcd (a ^ 2) c = 1 :=
        Nat.Coprime.pow_left 2 (prime_coprime_of_ne ha_p hc_p (by omega))
      have hcop_bc : Nat.gcd (b ^ 2) c = 1 :=
        Nat.Coprime.pow_left 2 (prime_coprime_of_ne hb_p hc_p (by omega))
      have hcop_Mb : Nat.gcd M (b ^ 2) = 1 := Nat.Coprime.mul_left hcop_M3b hcop_ab
      have hcop_Mc : Nat.gcd M c = 1 := Nat.Coprime.mul_left hcop_M3c hcop_ac
      have hcop_Mbc : Nat.gcd M (b ^ 2 * c) = 1 := Nat.Coprime.mul_right hcop_Mb hcop_Mc
      have hN_Mbc : N = M * (b ^ 2 * c) := by
        rw [hfac3, hS3_eq, hea_eq2, heb_eq2, hec1, Nat.pow_one]; simp only [M]; ac_rfl
      have hsig_N : (c + 1) * sigmaPow b 2 * sigma M = 2 * (M * (b ^ 2 * c)) := by
        have h1 := sigma_mul_coprime hM_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)) hcop_Mbc
        have h2 := sigma_mul_coprime (Nat.pow_pos (by omega : 0 < b)) (by omega : 0 < c) hcop_bc
        rw [sigma_prime_pow hb_p 2, sigma_prime hc_p] at h2
        rw [← hN_Mbc, hperf.2.2, hN_Mbc] at h1
        rw [h2] at h1
        calc (c + 1) * sigmaPow b 2 * sigma M = sigma M * (sigmaPow b 2 * (c + 1)) := by ac_rfl
          _ = 2 * (M * (b ^ 2 * c)) := h1.symm
      have hM_lt_b : ∀ r, IsPrime r → r ∣ M → r < b := by
        intro r hr hd
        rcases prime_dvd_mul hr hd with hrM3 | hra
        · have hlo_sub : ∀ p ∈ L_lo3, p ∈ L := fun p hp => hsplit3 ▸ List.mem_append_left L_hi3 hp
          have hmem_lo := (prime_dvd_blockProd_iff hr hperf.1 (fun x hx => hL_all x (hlo_sub x hx))).mp hrM3
          have hr_lt_a : r < a :=
            strictlyInc_append_lt (hsplit3.symm ▸ hinc) hmem_lo (by rw [hhi3_eq]; exact List.Mem.head _)
          omega
        · have heq : r = a := prime_dvd_prime_pow hr ha_p hra
          omega
      have hM3_lt_a : ∀ r, IsPrime r → r ∣ M3 → r < a := by
        intro r hr hrM3
        have hlo_sub : ∀ p ∈ L_lo3, p ∈ L := fun p hp => hsplit3 ▸ List.mem_append_left L_hi3 hp
        have hmem_lo := (prime_dvd_blockProd_iff hr hperf.1 (fun x hx => hL_all x (hlo_sub x hx))).mp hrM3
        exact strictlyInc_append_lt (hsplit3.symm ▸ hinc) hmem_lo (by rw [hhi3_eq]; exact List.Mem.head _)
      have hsig_a2_lt_b2 : sigmaPow a 2 < b ^ 2 := by
        rw [sigmaPow_two]
        have hb_ge : a + 2 ≤ b := by omega
        calc 1 + a + a ^ 2 < (a + 2) ^ 2 := by rw [Nat.pow_two, Nat.pow_two]; grind
          _ ≤ b ^ 2 := Nat.pow_le_pow_left hb_ge 2
      have hB_rat : sigma (b ^ 2 * c) * (b - 1) ^ 2 < (b ^ 2 * c) * b ^ 2 := by
        have := top_two_block_ratio (aQ := 2) (aP := 1) hb_p hc_p hb3 hbc
        simpa using this
      -- Split on c ∣ sigmaPow b 2 (Branch 3 vs Branch 4)!
      by_cases hc_dvd : c ∣ sigmaPow b 2
      · -- Branch 3: c ∣ Φ(b).
        rcases hc_dvd with ⟨u, hu⟩
        have hPhi_b : sigmaPow b 2 = u * c := by rw [hu, Nat.mul_comm]
        have hb_nd_c1 : ¬ b ∣ c + 1 := zelinsky_lemma1 hb3 hb_odd hc3 hc_odd ⟨u, hu⟩
        have hcop_b2_c1 : Nat.gcd (b ^ 2) (c + 1) = 1 :=
          Nat.Coprime.pow_left 2 (prime_coprime_of_not_dvd hb_p hb_nd_c1)
        have hb2_dvd_sigM : b ^ 2 ∣ sigma M := by
          have hdiv : b ^ 2 ∣ ((c + 1) * sigmaPow b 2) * sigma M := ⟨2 * M * c, by
            calc ((c + 1) * sigmaPow b 2) * sigma M = (c + 1) * sigmaPow b 2 * sigma M := by ac_rfl
              _ = 2 * (M * (b ^ 2 * c)) := hsig_N
              _ = b ^ 2 * (2 * M * c) := by ac_rfl⟩
          exact Nat.Coprime.dvd_of_dvd_mul_left
            (Nat.Coprime.mul_right hcop_b2_c1 (coprime_prime_pow_sigmaPow hb_p 2)) hdiv
        rcases hb2_dvd_sigM with ⟨v, hv⟩
        have hsigM_vb2 : sigma M = v * b ^ 2 := by rw [hv, Nat.mul_comm]
        have hv_pos : 1 ≤ v := by
          rcases Nat.eq_zero_or_pos v with rfl | h
          · have := sigma_pos hM_pos; rw [hsigM_vb2, Nat.zero_mul] at this; omega
          · exact h
        have h2M_eq : 2 * M = u * v * (c + 1) := by
          have h1 : (b ^ 2 * c) * (2 * M) = (b ^ 2 * c) * (u * v * (c + 1)) := by
            calc (b ^ 2 * c) * (2 * M) = 2 * (M * (b ^ 2 * c)) := by ac_rfl
              _ = (c + 1) * sigmaPow b 2 * sigma M := hsig_N.symm
              _ = (c + 1) * (u * c) * (v * b ^ 2) := by rw [hPhi_b, hsigM_vb2]
              _ = (b ^ 2 * c) * (u * v * (c + 1)) := by ac_rfl
          exact Nat.mul_left_cancel (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)) h1
        have h2N_eq : 2 * N = b ^ 2 * sigmaPow b 2 * v * (c + 1) := by
          calc 2 * N = 2 * (M * (b ^ 2 * c)) := by rw [hN_Mbc]
            _ = (2 * M) * (b ^ 2 * c) := by ac_rfl
            _ = (u * v * (c + 1)) * (b ^ 2 * c) := by rw [h2M_eq]
            _ = b ^ 2 * (u * c) * v * (c + 1) := by ac_rfl
            _ = b ^ 2 * sigmaPow b 2 * v * (c + 1) := by rw [← hPhi_b]
        have hvD2_2N : v * D ^ 2 < 2 * N := by
          have hu1 : 1 ≤ u := by
            rcases Nat.eq_zero_or_pos u with rfl | h
            · have := sigmaPow_pos b 2; rw [hPhi_b, Nat.zero_mul] at this; omega
            · exact h
          have hc_le : c ≤ sigmaPow b 2 := by rw [hPhi_b]; exact Nat.le_mul_of_pos_left c hu1
          calc v * D ^ 2 = b ^ 2 * c * v * c := by simp only [D, Nat.pow_two]; ac_rfl
            _ < b ^ 2 * sigmaPow b 2 * v * (c + 1) := by
              have h1 : c * c < sigmaPow b 2 * (c + 1) :=
                Nat.mul_lt_mul_of_le_of_lt hc_le (by omega) (sigmaPow_pos b 2)
              calc b ^ 2 * c * v * c = (b ^ 2 * v) * (c * c) := by ac_rfl
                _ < (b ^ 2 * v) * (sigmaPow b 2 * (c + 1)) :=
                    Nat.mul_lt_mul_of_pos_left h1 (Nat.mul_pos (Nat.pow_pos (by omega)) hv_pos)
                _ = b ^ 2 * sigmaPow b 2 * v * (c + 1) := by ac_rfl
            _ = 2 * N := h2N_eq.symm
        have hvb4c_2N : v * b ^ 4 * c < 2 * N := by
          have h1 : b ^ 2 * c < sigmaPow b 2 * (c + 1) :=
            Nat.mul_lt_mul_of_lt_of_lt (sigmaPow_gt_pow (by decide : 1 ≤ 2)) (by omega)
          calc v * b ^ 4 * c = (b ^ 2 * v) * (b ^ 2 * c) := by
                have : b ^ 4 = b ^ 2 * b ^ 2 := by rw [← Nat.pow_add]
                rw [this]; ac_rfl
            _ < (b ^ 2 * v) * (sigmaPow b 2 * (c + 1)) :=
                Nat.mul_lt_mul_of_pos_left h1 (Nat.mul_pos (Nat.pow_pos (by omega)) hv_pos)
            _ = 2 * N := by rw [h2N_eq]; ac_rfl
        -- Split on whether b ∣ sigmaPow a 2!
        by_cases hb_dvd_a : b ∣ sigmaPow a 2
        · -- Subcase 3b: a supplies one copy of b; since Φ(a) < b^2, a second supplier r₁ < a supplies the other!
          have hb2_nd_a : ¬ b ^ 2 ∣ sigmaPow a 2 := fun hd => by
            have := Nat.le_of_dvd (sigmaPow_pos a 2) hd; omega
          have hb_dvd_sigM3 : b ∣ sigma M3 := by
            have hsig_split : sigma M3 * sigmaPow a 2 = v * b ^ 2 := by
              rw [← hsigM_vb2]; simp only [M]
              rw [sigma_mul_coprime (by omega) (Nat.pow_pos (by omega)) hcop_M3a, sigma_prime_pow ha_p 2]
            rcases hb_dvd_a with ⟨k, hk⟩
            have hb_nd_k : ¬ b ∣ k := by
              intro ⟨t, ht⟩; apply hb2_nd_a; refine ⟨t, ?_⟩
              rw [hk, ht, Nat.pow_two]; ac_rfl
            have h1 : b ∣ k * sigma M3 := by
              have heq : b * (sigma M3 * k) = b * (v * b) := by
                calc b * (sigma M3 * k) = sigma M3 * (b * k) := by ac_rfl
                  _ = sigma M3 * sigmaPow a 2 := by rw [← hk]
                  _ = v * b ^ 2 := hsig_split
                  _ = b * (v * b) := by rw [Nat.pow_two]; ac_rfl
              exact ⟨v, by rw [Nat.mul_comm k (sigma M3)]; exact (Nat.mul_left_cancel (by omega : 0 < b) heq).symm ▸ (Nat.mul_comm v b)⟩
            exact Nat.Coprime.dvd_of_dvd_mul_left (prime_coprime_of_not_dvd hb_p hb_nd_k) h1
          rcases component_extract_prime hb_p (by omega : 0 < M3) hb_dvd_sigM3 with
            ⟨r₁, e₁, M₀, hr₁_p, he₁, hM₀_pos, hM3_eq, hcop_M0r1, _, hb_dvd_r1⟩
          have hr₁_dvd_M3 : r₁ ∣ M3 := by
            rw [hM3_eq]
            exact Nat.dvd_trans ⟨r₁ ^ (e₁ - 1), by rw [Nat.mul_comm, ← Nat.pow_succ]; exact congrArg (r₁ ^ ·) (by omega)⟩
              (Nat.dvd_mul_left _ _)
          have hr₁_lt_a : r₁ < a := hM3_lt_a r₁ hr₁_p hr₁_dvd_M3
          have hr₁_odd : r₁ % 2 = 1 := by
            have hdN : r₁ ∣ N := Nat.dvd_trans hr₁_dvd_M3 ⟨S3, hfac3⟩
            rcases hdN with ⟨k, hk⟩
            by_cases h : r₁ % 2 = 1; (· exact h)
            exfalso; have h0 : r₁ % 2 = 0 := by omega
            have : N % 2 = 0 := by rw [hk, Nat.mul_mod, h0, Nat.zero_mul]
            have := hperf.2.1; omega
          have hr₁3 : 3 ≤ r₁ := odd_prime_ge_three hr₁_p hr₁_odd
          -- Step-1 abundancy gap (d = 3, block = a^2 * b^2 * c) gives a < 48 * M₀^2!
          have ha_48M02 : a < 48 * M₀ ^ 2 := by
            have hcop_M0_S3 : Nat.gcd M₀ S3 = 1 := (Nat.coprime_mul_iff_left.mp (hM3_eq ▸ hcop3)).1
            have hcop_r1_S3 : Nat.gcd (r₁ ^ e₁) S3 = 1 := (Nat.coprime_mul_iff_left.mp (hM3_eq ▸ hcop3)).2
            have hstep := abundancy_gap_step1 hperf hM₀_pos hS3_gt1 (by decide : 2 ≤ 3) hr₁_p hr₁3 he₁
              hr₁_lt_a (by omega : a ≤ b) hb_dvd_r1 (by rw [hfac3, hM3_eq])
              hcop_M0r1 hcop_M0_S3 hcop_r1_S3 hS3_rat
            simpa using hstep.2.2
          -- Identity σ(M) = v * b^2 gives M₀ * a^2 < v * b!
          have hM0a2_vb : M₀ * a ^ 2 < v * b := by
            have hsig_M_all : sigma M = sigma M₀ * sigmaPow r₁ e₁ * sigmaPow a 2 := by
              simp only [M]
              rw [sigma_mul_coprime (by omega) (Nat.pow_pos (by omega)) hcop_M3a,
                  hM3_eq, sigma_mul_coprime hM₀_pos (Nat.pow_pos (by omega)) hcop_M0r1,
                  sigma_prime_pow hr₁_p e₁, sigma_prime_pow ha_p 2]
            have hsig_r1_ge : b ≤ sigmaPow r₁ e₁ := Nat.le_of_dvd (sigmaPow_pos r₁ e₁) hb_dvd_r1
            have h1 : b * (M₀ * a ^ 2) < b * (v * b) := by
              calc b * (M₀ * a ^ 2) = M₀ * b * a ^ 2 := by ac_rfl
                _ ≤ sigma M₀ * sigmaPow r₁ e₁ * a ^ 2 :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul (sigma_ge_self hM₀_pos) hsig_r1_ge)
                _ < sigma M₀ * sigmaPow r₁ e₁ * sigmaPow a 2 :=
                    Nat.mul_lt_mul_of_pos_left (sigmaPow_gt_pow (by decide : 1 ≤ 2))
                      (Nat.mul_pos (sigma_pos hM₀_pos) (sigmaPow_pos r₁ e₁))
                _ = sigma M := hsig_M_all.symm
                _ = v * b ^ 2 := hsigM_vb2
                _ = b * (v * b) := by rw [Nat.pow_two]; ac_rfl
            exact Nat.lt_of_mul_lt_mul_left h1
          -- Eliminate M₀: a^5 < 48 * b^2 * v^2 => a^5 * b^6 * c^2 < 192 * N^2!
          have ha5 : a ^ 5 < 48 * b ^ 2 * v ^ 2 := by
            have hsq := Nat.pow_lt_pow_left hM0a2_vb (by decide : 2 ≠ 0)
            rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_pow] at hsq
            have h1 : M₀ ^ 2 * a ^ 5 < M₀ ^ 2 * (48 * b ^ 2 * v ^ 2) := by
              calc M₀ ^ 2 * a ^ 5 = a * (M₀ ^ 2 * a ^ 4) := by
                    have : a ^ 5 = a * a ^ 4 := by rw [Nat.pow_succ, Nat.mul_comm]
                    rw [this]; ac_rfl
                _ < (48 * M₀ ^ 2) * (v ^ 2 * b ^ 2) := Nat.mul_lt_mul_of_lt_of_lt ha_48M02 hsq
                _ = M₀ ^ 2 * (48 * b ^ 2 * v ^ 2) := by ac_rfl
            exact Nat.lt_of_mul_lt_mul_left h1
          have ha5b6c2 : a ^ 5 * b ^ 6 * c ^ 2 < 192 * N ^ 2 := by
            have hsq := Nat.pow_lt_pow_left hvb4c_2N (by decide : 2 ≠ 0)
            rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_pow] at hsq
            have h48_4 : 48 * 2 ^ 2 = 192 := by decide
            calc a ^ 5 * b ^ 6 * c ^ 2
                = a ^ 5 * (b ^ 6 * c ^ 2) := by ac_rfl
              _ < (48 * b ^ 2 * v ^ 2) * (b ^ 6 * c ^ 2) :=
                  Nat.mul_lt_mul_of_pos_right ha5 (Nat.mul_pos (Nat.pow_pos (by omega : 0 < b)) (Nat.pow_pos (by omega : 0 < c)))
              _ = 48 * (v ^ 2 * b ^ 8 * c ^ 2) := by
                  have : b ^ 8 = b ^ 2 * b ^ 6 := by rw [← Nat.pow_add]
                  rw [this]; ac_rfl
              _ < 48 * (2 ^ 2 * N ^ 2) := Nat.mul_lt_mul_of_pos_left hsq (by decide)
              _ = 192 * N ^ 2 := by rw [← Nat.mul_assoc, h48_4]
          have h2c_3b2 : 2 * c < 3 * b ^ 2 := by
            have hc_le : c ≤ sigmaPow b 2 := by
              rw [hPhi_b]; apply Nat.le_mul_of_pos_left
              rcases Nat.eq_zero_or_pos u with rfl | h
              · have := sigmaPow_pos b 2; rw [hPhi_b, Nat.zero_mul] at this; omega
              · exact h
            calc 2 * c ≤ 2 * sigmaPow b 2 := Nat.mul_le_mul_left 2 hc_le
              _ < 3 * b ^ 2 := two_mul_sigmaPow_lt hb3
          exact t25_of_branch3b hperf.1 (by omega) (by omega) ha5b6c2 h2c_3b2 hD25
        · -- Subcase 3a: b ∤ Φ(a) => a^2 ≤ v => T^2 = a^2 * D^2 ≤ v * D^2 < 2 * N!
          have ha2_le_v : a ^ 2 ≤ v := by
            have hsig_split : sigma M3 * sigmaPow a 2 = v * b ^ 2 := by
              rw [← hsigM_vb2]; simp only [M]
              rw [sigma_mul_coprime (by omega) (Nat.pow_pos (by omega)) hcop_M3a, sigma_prime_pow ha_p 2]
            have hcop_b2a : Nat.gcd (b ^ 2) (sigmaPow a 2) = 1 :=
              Nat.Coprime.pow_left 2 (prime_coprime_of_not_dvd hb_p hb_dvd_a)
            have hdiv : sigmaPow a 2 ∣ v := by
              have h1 : sigmaPow a 2 ∣ b ^ 2 * v := ⟨sigma M3, by rw [Nat.mul_comm (b ^ 2) v, ← hsig_split, Nat.mul_comm]⟩
              exact Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.symm hcop_b2a) h1
            exact Nat.le_trans (Nat.le_of_lt (sigmaPow_gt_pow (by decide : 1 ≤ 2))) (Nat.le_of_dvd hv_pos hdiv)
          have hT2 : T ^ 2 < 2 * N := by
            calc T ^ 2 = a ^ 2 * D ^ 2 := by simp only [T, D, Nat.mul_pow]; ac_rfl
              _ ≤ v * D ^ 2 := Nat.mul_le_mul_right _ ha2_le_v
              _ < 2 * N := hvD2_2N
          exact t25_of_t2_lt_2N hperf.1 hT2
      · -- Branch 4: c ∤ Φ(b). Split on v_b(c + 1) ∈ {0, 1, 2}!
        rcases split_Q_val_P_succ hb_p hb3 hc_odd with hnd_b | ⟨m, hm1, hc1_eq, hnd_bm⟩ | ⟨m, hm1, hc1_eq⟩
        · -- g = b^2 (b ∤ c + 1): b^2 * c ∣ sigma M => T^2 < D^2 * b^2 < 2 * N!
          have hbc_dvd : b ^ 2 * c ∣ sigma M := by
            have hdiv : b ^ 2 * c ∣ ((c + 1) * sigmaPow b 2) * sigma M := ⟨2 * M, by
              calc ((c + 1) * sigmaPow b 2) * sigma M = (c + 1) * sigmaPow b 2 * sigma M := by ac_rfl
                _ = 2 * (M * (b ^ 2 * c)) := hsig_N
                _ = (b ^ 2 * c) * (2 * M) := by ac_rfl⟩
            have hcop_c_c1 : Nat.gcd c (c + 1) = 1 := prime_coprime_of_not_dvd hc_p (fun h => by
              have := (Nat.dvd_add_right (Nat.dvd_refl c)).mp h
              have := Nat.le_of_dvd (by decide : 0 < 1) this; omega)
            have hcop1 : Nat.gcd (b ^ 2) ((c + 1) * sigmaPow b 2) = 1 :=
              Nat.Coprime.mul_right (Nat.Coprime.pow_left 2 (prime_coprime_of_not_dvd hb_p hnd_b))
                (coprime_prime_pow_sigmaPow hb_p 2)
            have hcop2 : Nat.gcd c ((c + 1) * sigmaPow b 2) = 1 :=
              Nat.Coprime.mul_right hcop_c_c1 (prime_coprime_of_not_dvd hc_p hc_dvd)
            exact Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.mul_left hcop1 hcop2) hdiv
          rcases hbc_dvd with ⟨v, hv⟩
          have hv_pos : 1 ≤ v := by
            rcases Nat.eq_zero_or_pos v with rfl | h
            · have := sigma_pos hM_pos; rw [hv, Nat.mul_zero] at this; omega
            · exact h
          have h2M_eq : 2 * M = (c + 1) * sigmaPow b 2 * v := by
            have h1 : (b ^ 2 * c) * (2 * M) = (b ^ 2 * c) * ((c + 1) * sigmaPow b 2 * v) := by
              calc (b ^ 2 * c) * (2 * M) = 2 * (M * (b ^ 2 * c)) := by ac_rfl
                _ = (c + 1) * sigmaPow b 2 * sigma M := hsig_N.symm
                _ = (c + 1) * sigmaPow b 2 * (b ^ 2 * c * v) := by rw [hv]
                _ = (b ^ 2 * c) * ((c + 1) * sigmaPow b 2 * v) := by ac_rfl
            exact Nat.mul_left_cancel (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)) h1
          have hT2 : T ^ 2 < 2 * N := by
            have h1 : a ^ 2 * b ^ 2 * c ^ 2 < (c + 1) * sigmaPow b 2 * (b ^ 2 * c) := by
              have h2 : c * a ^ 2 < (c + 1) * sigmaPow b 2 :=
                Nat.mul_lt_mul_of_lt_of_lt (by omega : c < c + 1)
                  (Nat.lt_trans (Nat.pow_lt_pow_left hab (by decide : 2 ≠ 0)) (sigmaPow_gt_pow (by decide : 1 ≤ 2)))
              calc a ^ 2 * b ^ 2 * c ^ 2 = (c * a ^ 2) * (b ^ 2 * c) := by rw [Nat.pow_two c]; ac_rfl
                _ < ((c + 1) * sigmaPow b 2) * (b ^ 2 * c) :=
                    Nat.mul_lt_mul_of_pos_right h2 (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega))
            calc T ^ 2 = a ^ 2 * b ^ 2 * c ^ 2 := by simp only [T, Nat.mul_pow]
              _ < (c + 1) * sigmaPow b 2 * (b ^ 2 * c) := h1
              _ ≤ (c + 1) * sigmaPow b 2 * v * (b ^ 2 * c) := by
                  calc (c + 1) * sigmaPow b 2 * (b ^ 2 * c)
                      = ((c + 1) * sigmaPow b 2 * (b ^ 2 * c)) * 1 := (Nat.mul_one _).symm
                    _ ≤ ((c + 1) * sigmaPow b 2 * (b ^ 2 * c)) * v := Nat.mul_le_mul_left _ hv_pos
                    _ = (c + 1) * sigmaPow b 2 * v * (b ^ 2 * c) := by ac_rfl
              _ = 2 * N := by rw [← h2M_eq, hN_Mbc]; ac_rfl
          exact t25_of_t2_lt_2N hperf.1 hT2
        · -- g = b (c + 1 = 2 * m * b, b ∤ m): b * c ∣ sigma M => T^11 < 192^3 * N^6!
          have hbc_dvd : b * c ∣ sigma M := by
            have hcm : Nat.gcd c m = 1 := prime_coprime_of_not_dvd hc_p (fun hd => by
              have hm_le : c ≤ m := Nat.le_of_dvd (by omega) hd
              have : 2 * c ≤ 2 * m * b := by
                calc 2 * c ≤ 2 * m := Nat.mul_le_mul_left 2 hm_le
                  _ = 2 * m * 1 := (Nat.mul_one _).symm
                  _ ≤ 2 * m * b := Nat.mul_le_mul_left _ (by omega)
              omega)
            have hsig_red : m * sigmaPow b 2 * sigma M = b * c * M := by
              have h1 : (2 * b) * (m * sigmaPow b 2 * sigma M) = (2 * b) * (b * c * M) := by
                calc (2 * b) * (m * sigmaPow b 2 * sigma M)
                    = (2 * m * b) * sigmaPow b 2 * sigma M := by ac_rfl
                  _ = (c + 1) * sigmaPow b 2 * sigma M := by rw [← hc1_eq]
                  _ = 2 * (M * (b ^ 2 * c)) := hsig_N
                  _ = (2 * b) * (b * c * M) := by rw [Nat.pow_two]; ac_rfl
              exact Nat.mul_left_cancel (by omega : 0 < 2 * b) h1
            have hdiv : b * c ∣ (m * sigmaPow b 2) * sigma M := ⟨M, by rw [hsig_red]⟩
            have hcop1 : Nat.gcd b (m * sigmaPow b 2) = 1 :=
              Nat.Coprime.mul_right (prime_coprime_of_not_dvd hb_p hnd_bm) (coprime_prime_pow_sigmaPow hb_p 1 |> fun _ => by
                have := coprime_prime_pow_sigmaPow hb_p 2
                exact Nat.Coprime.coprime_dvd_left ⟨b, by rw [Nat.pow_two]⟩ this)
            have hcop2 : Nat.gcd c (m * sigmaPow b 2) = 1 :=
              Nat.Coprime.mul_right hcm (prime_coprime_of_not_dvd hc_p hc_dvd)
            exact Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.mul_left hcop1 hcop2) hdiv
          rcases hbc_dvd with ⟨v, hv⟩
          have hsigM_vbc : sigma M = v * (b * c) := by rw [hv, Nat.mul_comm]
          have hv_pos : 1 ≤ v := by
            rcases Nat.eq_zero_or_pos v with rfl | h
            · have := sigma_pos hM_pos; rw [hsigM_vbc, Nat.zero_mul] at this; omega
            · exact h
          have hM_eq_mv : M = m * v * sigmaPow b 2 := by
            have h1 : (2 * b ^ 2 * c) * M = (2 * b ^ 2 * c) * (m * v * sigmaPow b 2) := by
              calc (2 * b ^ 2 * c) * M = 2 * (M * (b ^ 2 * c)) := by ac_rfl
                _ = (c + 1) * sigmaPow b 2 * sigma M := hsig_N.symm
                _ = (2 * m * b) * sigmaPow b 2 * (v * (b * c)) := by rw [hc1_eq, hsigM_vbc]
                _ = (2 * b ^ 2 * c) * (m * v * sigmaPow b 2) := by rw [Nat.pow_two]; ac_rfl
            exact Nat.mul_left_cancel (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by omega))) (by omega)) h1
          have hD2bv_2N : D ^ 2 * b * v < 2 * N := by
            have h2N : 2 * N = c * (c + 1) * sigmaPow b 2 * b * v := by
              calc 2 * N = 2 * (M * (b ^ 2 * c)) := by rw [hN_Mbc]
                _ = 2 * (m * v * sigmaPow b 2 * (b ^ 2 * c)) := by rw [hM_eq_mv]
                _ = c * (2 * m * b) * sigmaPow b 2 * b * v := by rw [Nat.pow_two]; ac_rfl
                _ = c * (c + 1) * sigmaPow b 2 * b * v := by rw [← hc1_eq]
            have h1 : b ^ 2 * c < sigmaPow b 2 * (c + 1) :=
              Nat.mul_lt_mul_of_lt_of_lt (sigmaPow_gt_pow (by decide : 1 ≤ 2)) (by omega)
            calc D ^ 2 * b * v = (c * b * v) * (b ^ 2 * c) := by
                  simp only [D, Nat.pow_two]; ac_rfl
              _ < (c * b * v) * (sigmaPow b 2 * (c + 1)) :=
                  Nat.mul_lt_mul_of_pos_left h1 (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hv_pos)
              _ = 2 * N := by rw [h2N]; ac_rfl
          -- Check if either b or c divides Φ(a); notice b * c > Φ(a) so NOT both!
          have hbc_gt_Phia : sigmaPow a 2 < b * c :=
            Nat.lt_trans hsig_a2_lt_b2 (by rw [Nat.pow_two]; exact Nat.mul_lt_mul_of_pos_left hbc (by omega))
          by_cases hsup_a : b ∣ sigmaPow a 2 ∨ c ∣ sigmaPow a 2
          · -- a is one of the 2 suppliers; the other supplier r₁ < a supplies the other prime of {b, c}!
            have hsig_split : sigma M3 * sigmaPow a 2 = v * (b * c) := by
              rw [← hsigM_vbc]; simp only [M]
              rw [sigma_mul_coprime (by omega) (Nat.pow_pos (by omega)) hcop_M3a, sigma_prime_pow ha_p 2]
            have hex_other : ∃ P_other, IsPrime P_other ∧ b ≤ P_other ∧ P_other ∣ sigma M3 ∧
                (∃ M₀ r₁ e₁, IsPrime r₁ ∧ 1 ≤ e₁ ∧ 0 < M₀ ∧ M3 = M₀ * r₁ ^ e₁ ∧
                  Nat.gcd M₀ (r₁ ^ e₁) = 1 ∧ P_other ∣ sigmaPow r₁ e₁ ∧ M₀ ≤ v) := by
              rcases hsup_a with hb_a | hc_a
              · -- b ∣ Φ(a), so c ∤ Φ(a) (else b*c ∣ Φ(a) < b*c!), hence c ∣ sigma M3!
                have hc_nd_a : ¬ c ∣ sigmaPow a 2 := by
                  intro hca
                  have hbc_a : b * c ∣ sigmaPow a 2 :=
                    Nat.Coprime.mul_dvd_of_dvd_of_dvd (prime_coprime_of_ne hb_p hc_p (by omega)) hb_a hca
                  have := Nat.le_of_dvd (sigmaPow_pos a 2) hbc_a; omega
                have hc_M3 : c ∣ sigma M3 := by
                  have hdiv : c ∣ sigmaPow a 2 * sigma M3 := ⟨v * b, by rw [Nat.mul_comm (sigmaPow a 2), hsig_split]; ac_rfl⟩
                  exact Nat.Coprime.dvd_of_dvd_mul_left (prime_coprime_of_not_dvd hc_p hc_nd_a) hdiv
                rcases component_extract_prime hc_p (by omega : 0 < M3) hc_M3 with
                  ⟨r₁, e₁, M₀, hr₁_p, he₁, hM₀_pos, hM3_eq, hcop_M0r1, _, hc_r1⟩
                have hM0_le_v : M₀ ≤ v := by
                  rcases hb_a with ⟨k1, hk1⟩
                  rcases hc_r1 with ⟨k2, hk2⟩
                  have h1 : (b * c) * (sigma M₀ * (k1 * k2)) = (b * c) * v := by
                    calc (b * c) * (sigma M₀ * (k1 * k2))
                        = (sigma M₀ * (c * k2)) * (b * k1) := by ac_rfl
                      _ = sigma M3 * sigmaPow a 2 := by
                          rw [← hk1, ← hk2, hM3_eq, sigma_mul_coprime hM₀_pos (Nat.pow_pos (by have := hr₁_p.1; omega)) hcop_M0r1,
                              sigma_prime_pow hr₁_p e₁]
                      _ = (b * c) * v := by rw [hsig_split]; ac_rfl
                  have hdv : sigma M₀ ∣ v := ⟨k1 * k2, (Nat.mul_left_cancel (Nat.mul_pos (by omega) (by omega)) h1).symm⟩
                  exact Nat.le_trans (sigma_ge_self hM₀_pos) (Nat.le_of_dvd hv_pos hdv)
                exact ⟨c, hc_p, by omega, hc_M3, M₀, r₁, e₁, hr₁_p, he₁, hM₀_pos, hM3_eq, hcop_M0r1, hc_r1, hM0_le_v⟩
              · -- c ∣ Φ(a), so b ∤ Φ(a), hence b ∣ sigma M3!
                have hb_nd_a : ¬ b ∣ sigmaPow a 2 := by
                  intro hba
                  have hbc_a : b * c ∣ sigmaPow a 2 :=
                    Nat.Coprime.mul_dvd_of_dvd_of_dvd (prime_coprime_of_ne hb_p hc_p (by omega)) hba hc_a
                  have := Nat.le_of_dvd (sigmaPow_pos a 2) hbc_a; omega
                have hb_M3 : b ∣ sigma M3 := by
                  have hdiv : b ∣ sigmaPow a 2 * sigma M3 := ⟨v * c, by rw [Nat.mul_comm (sigmaPow a 2), hsig_split]; ac_rfl⟩
                  exact Nat.Coprime.dvd_of_dvd_mul_left (prime_coprime_of_not_dvd hb_p hb_nd_a) hdiv
                rcases component_extract_prime hb_p (by omega : 0 < M3) hb_M3 with
                  ⟨r₁, e₁, M₀, hr₁_p, he₁, hM₀_pos, hM3_eq, hcop_M0r1, _, hb_r1⟩
                have hM0_le_v : M₀ ≤ v := by
                  rcases hc_a with ⟨k1, hk1⟩
                  rcases hb_r1 with ⟨k2, hk2⟩
                  have h1 : (b * c) * (sigma M₀ * (k1 * k2)) = (b * c) * v := by
                    calc (b * c) * (sigma M₀ * (k1 * k2))
                        = (sigma M₀ * (b * k2)) * (c * k1) := by ac_rfl
                      _ = sigma M3 * sigmaPow a 2 := by
                          rw [← hk1, ← hk2, hM3_eq, sigma_mul_coprime hM₀_pos (Nat.pow_pos (by have := hr₁_p.1; omega)) hcop_M0r1,
                              sigma_prime_pow hr₁_p e₁]
                      _ = (b * c) * v := by rw [hsig_split]; ac_rfl
                  have hdv : sigma M₀ ∣ v := ⟨k1 * k2, (Nat.mul_left_cancel (Nat.mul_pos (by omega) (by omega)) h1).symm⟩
                  exact Nat.le_trans (sigma_ge_self hM₀_pos) (Nat.le_of_dvd hv_pos hdv)
                exact ⟨b, hb_p, Nat.le_refl b, hb_M3, M₀, r₁, e₁, hr₁_p, he₁, hM₀_pos, hM3_eq, hcop_M0r1, hb_r1, hM0_le_v⟩
            rcases hex_other with ⟨P_other, _, hPo_ge_b, _, M₀, r₁, e₁, hr₁_p, he₁, hM₀_pos, hM3_eq, hcop_M0r1, hPo_r1, hM0_le_v⟩
            have hr₁_dvd_M3 : r₁ ∣ M3 := by
              rw [hM3_eq]
              exact Nat.dvd_trans ⟨r₁ ^ (e₁ - 1), by rw [Nat.mul_comm, ← Nat.pow_succ]; exact congrArg (r₁ ^ ·) (by omega)⟩
                (Nat.dvd_mul_left _ _)
            have hr₁_lt_a : r₁ < a := hM3_lt_a r₁ hr₁_p hr₁_dvd_M3
            have hr₁_odd : r₁ % 2 = 1 := by
              have hdN : r₁ ∣ N := Nat.dvd_trans hr₁_dvd_M3 ⟨S3, hfac3⟩
              rcases hdN with ⟨k, hk⟩
              by_cases h : r₁ % 2 = 1; (· exact h)
              exfalso; have h0 : r₁ % 2 = 0 := by omega
              have : N % 2 = 0 := by rw [hk, Nat.mul_mod, h0, Nat.zero_mul]
              have := hperf.2.1; omega
            have hr₁3 : 3 ≤ r₁ := odd_prime_ge_three hr₁_p hr₁_odd
            have hcop_M0_S3 : Nat.gcd M₀ S3 = 1 := (Nat.coprime_mul_iff_left.mp (hM3_eq ▸ hcop3)).1
            have hcop_r1_S3 : Nat.gcd (r₁ ^ e₁) S3 = 1 := (Nat.coprime_mul_iff_left.mp (hM3_eq ▸ hcop3)).2
            have hstep := abundancy_gap_step1 hperf hM₀_pos hS3_gt1 (by decide : 2 ≤ 3) hr₁_p hr₁3 he₁
              hr₁_lt_a (by omega : a ≤ P_other) hPo_r1 (by rw [hfac3, hM3_eq])
              hcop_M0r1 hcop_M0_S3 hcop_r1_S3 hS3_rat
            have ha_48v2 : a < 48 * v ^ 2 :=
              Nat.lt_of_lt_of_le (by simpa using hstep.2.2) (Nat.mul_le_mul_left 48 (Nat.pow_le_pow_left hM0_le_v 2))
            -- Eliminate v^2: D^4 * a^3 < 192 * N^2 => T^11 < 192^3 * N^6!
            have hD4a3 : D ^ 4 * a ^ 3 < 192 * N ^ 2 := by
              have hsq : D ^ 4 * b ^ 2 * v ^ 2 < 4 * N ^ 2 := by
                have h0 := Nat.pow_lt_pow_left hD2bv_2N (by decide : 2 ≠ 0)
                have hL0 : (D ^ 2 * b * v) ^ 2 = D ^ 4 * b ^ 2 * v ^ 2 := by
                  calc (D ^ 2 * b * v) ^ 2 = (D ^ 2 * b) ^ 2 * v ^ 2 := Nat.mul_pow _ _ 2
                    _ = ((D ^ 2) ^ 2 * b ^ 2) * v ^ 2 := by rw [Nat.mul_pow]
                    _ = D ^ 4 * b ^ 2 * v ^ 2 := by rw [← Nat.pow_mul]
                have hR0 : (2 * N) ^ 2 = 4 * N ^ 2 := by rw [Nat.mul_pow]
                rwa [hL0, hR0] at h0
              have h1 : v ^ 2 * (D ^ 4 * a ^ 3) < v ^ 2 * (192 * N ^ 2) := by
                have ha2_le_b2 : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left (by omega) 2
                have h48_4 : 48 * 4 = 192 := by decide
                calc v ^ 2 * (D ^ 4 * a ^ 3)
                    = a * (D ^ 4 * a ^ 2 * v ^ 2) := by
                      have : a ^ 3 = a * a ^ 2 := by rw [Nat.pow_succ, Nat.mul_comm]
                      rw [this]; ac_rfl
                  _ ≤ a * (D ^ 4 * b ^ 2 * v ^ 2) :=
                      Nat.mul_le_mul_left a (Nat.mul_le_mul_right (v ^ 2) (Nat.mul_le_mul_left (D ^ 4) ha2_le_b2))
                  _ < (48 * v ^ 2) * (4 * N ^ 2) := Nat.mul_lt_mul_of_lt_of_lt ha_48v2 hsq
                  _ = v ^ 2 * (192 * N ^ 2) := by rw [← h48_4]; ac_rfl
              exact Nat.lt_of_mul_lt_mul_left h1
            have hT11 : T ^ 11 < 192 ^ 3 * N ^ 6 := by
              have h3 : D ^ 12 * a ^ 9 < 192 ^ 3 * N ^ 6 := by
                have h0 := Nat.pow_lt_pow_left hD4a3 (by decide : 3 ≠ 0)
                have hL0 : (D ^ 4 * a ^ 3) ^ 3 = D ^ 12 * a ^ 9 := by
                  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
                have hR0 : (192 * N ^ 2) ^ 3 = 192 ^ 3 * N ^ 6 := by
                  rw [Nat.mul_pow, ← Nat.pow_mul]
                rwa [hL0, hR0] at h0
              have ha2_le_D : a ^ 2 ≤ D := by
                simp only [D]; rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
              have h1 : D * T ^ 11 < D * (192 ^ 3 * N ^ 6) := by
                calc D * T ^ 11 = D ^ 12 * a ^ 9 * a ^ 2 := by
                      have hT : T = a * D := by simp only [T, D]; ac_rfl
                      rw [hT, Nat.mul_pow]
                      have hD12 : D ^ 12 = D * D ^ 11 := by rw [Nat.pow_succ, Nat.mul_comm]
                      have ha11 : a ^ 11 = a ^ 9 * a ^ 2 := by rw [← Nat.pow_add]
                      rw [hD12, ha11]; ac_rfl
                  _ ≤ D ^ 12 * a ^ 9 * D := Nat.mul_le_mul_left _ ha2_le_D
                  _ = D * (D ^ 12 * a ^ 9) := by ac_rfl
                  _ < D * (192 ^ 3 * N ^ 6) := Nat.mul_lt_mul_of_pos_left h3 (Nat.mul_pos (by omega) (by omega))
              exact Nat.lt_of_mul_lt_mul_left h1
            exact t25_of_t11_lt hperf.1 hT11
          · -- Neither b nor c divides Φ(a) => a^2 ≤ v => T^2 < 2 * N!
            have hb_nd_a : ¬ b ∣ sigmaPow a 2 := fun h => hsup_a (Or.inl h)
            have hc_nd_a : ¬ c ∣ sigmaPow a 2 := fun h => hsup_a (Or.inr h)
            have ha2_le_v : a ^ 2 ≤ v := by
              have hsig_split : sigma M3 * sigmaPow a 2 = v * (b * c) := by
                rw [← hsigM_vbc]; simp only [M]
                rw [sigma_mul_coprime (by omega) (Nat.pow_pos (by omega)) hcop_M3a, sigma_prime_pow ha_p 2]
              have hcop : Nat.gcd (b * c) (sigmaPow a 2) = 1 :=
                Nat.Coprime.mul_left (prime_coprime_of_not_dvd hb_p hb_nd_a) (prime_coprime_of_not_dvd hc_p hc_nd_a)
              have hdiv : sigmaPow a 2 ∣ v := by
                have h1 : sigmaPow a 2 ∣ (b * c) * v := ⟨sigma M3, by rw [Nat.mul_comm (b * c), ← hsig_split, Nat.mul_comm]⟩
                exact Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.symm hcop) h1
              exact Nat.le_trans (Nat.le_of_lt (sigmaPow_gt_pow (by decide : 1 ≤ 2))) (Nat.le_of_dvd hv_pos hdiv)
            have hT2 : T ^ 2 < 2 * N := by
              calc T ^ 2 = a ^ 2 * D ^ 2 := by simp only [T, D, Nat.mul_pow]; ac_rfl
                _ ≤ v * D ^ 2 := Nat.mul_le_mul_right _ ha2_le_v
                _ ≤ D ^ 2 * b * v := by
                    calc v * D ^ 2 = D ^ 2 * 1 * v := by ac_rfl
                      _ ≤ D ^ 2 * b * v := Nat.mul_le_mul_right v (Nat.mul_le_mul_left _ (by omega))
                _ < 2 * N := hD2bv_2N
            exact t25_of_t2_lt_2N hperf.1 hT2
        · -- g = 1 (c + 1 = 2 * m * b^2): c ≥ 2 * b^2 - 1 > Φ(a), so c ∤ Φ(a) => a^2 ≤ v => T^2 < 2 * N!
          have hc_dvd_sigM : c ∣ sigma M := by
            have hcm : Nat.gcd c m = 1 := prime_coprime_of_not_dvd hc_p (fun hd => by
              have hm_le : c ≤ m := Nat.le_of_dvd (by omega) hd
              have : 2 * c ≤ 2 * m * b ^ 2 := by
                calc 2 * c ≤ 2 * m := Nat.mul_le_mul_left 2 hm_le
                  _ = 2 * m * 1 := (Nat.mul_one _).symm
                  _ ≤ 2 * m * b ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
              omega)
            have hsig_red : m * sigmaPow b 2 * sigma M = c * M := by
              have h1 : (2 * b ^ 2) * (m * sigmaPow b 2 * sigma M) = (2 * b ^ 2) * (c * M) := by
                calc (2 * b ^ 2) * (m * sigmaPow b 2 * sigma M)
                    = (2 * m * b ^ 2) * sigmaPow b 2 * sigma M := by ac_rfl
                  _ = (c + 1) * sigmaPow b 2 * sigma M := by rw [← hc1_eq]
                  _ = 2 * (M * (b ^ 2 * c)) := hsig_N
                  _ = (2 * b ^ 2) * (c * M) := by ac_rfl
              exact Nat.mul_left_cancel (Nat.mul_pos (by decide) (Nat.pow_pos (by omega))) h1
            have hdiv : c ∣ (m * sigmaPow b 2) * sigma M := ⟨M, by rw [hsig_red]⟩
            exact Nat.Coprime.dvd_of_dvd_mul_left
              (Nat.Coprime.mul_right hcm (prime_coprime_of_not_dvd hc_p hc_dvd)) hdiv
          rcases hc_dvd_sigM with ⟨v, hv⟩
          have hsigM_vc : sigma M = v * c := by rw [hv, Nat.mul_comm]
          have hv_pos : 1 ≤ v := by
            rcases Nat.eq_zero_or_pos v with rfl | h
            · have := sigma_pos hM_pos; rw [hsigM_vc, Nat.zero_mul] at this; omega
            · exact h
          have hc_gt_Phia : sigmaPow a 2 < c := by
            have h2b2 : 2 * b ^ 2 ≤ c + 1 := by
              rw [hc1_eq]
              calc 2 * b ^ 2 = 2 * 1 * b ^ 2 := by omega
                _ ≤ 2 * m * b ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hm1)
            have hb2_pos : 1 ≤ b ^ 2 := Nat.pow_pos (by omega)
            omega
          have hc_nd_a : ¬ c ∣ sigmaPow a 2 := fun hd => by
            have := Nat.le_of_dvd (sigmaPow_pos a 2) hd; omega
          have ha2_le_v : a ^ 2 ≤ v := by
            have hsig_split : sigma M3 * sigmaPow a 2 = v * c := by
              rw [← hsigM_vc]; simp only [M]
              rw [sigma_mul_coprime (by omega) (Nat.pow_pos (by omega)) hcop_M3a, sigma_prime_pow ha_p 2]
            have hdiv : sigmaPow a 2 ∣ v := by
              have h1 : sigmaPow a 2 ∣ c * v := ⟨sigma M3, by rw [Nat.mul_comm c v, ← hsig_split, Nat.mul_comm]⟩
              exact Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.symm (prime_coprime_of_not_dvd hc_p hc_nd_a)) h1
            exact Nat.le_trans (Nat.le_of_lt (sigmaPow_gt_pow (by decide : 1 ≤ 2))) (Nat.le_of_dvd hv_pos hdiv)
          have hM_eq_mv : M = m * v * sigmaPow b 2 := by
            have h1 : (2 * b ^ 2 * c) * M = (2 * b ^ 2 * c) * (m * v * sigmaPow b 2) := by
              calc (2 * b ^ 2 * c) * M = 2 * (M * (b ^ 2 * c)) := by ac_rfl
                _ = (c + 1) * sigmaPow b 2 * sigma M := hsig_N.symm
                _ = (2 * m * b ^ 2) * sigmaPow b 2 * (v * c) := by rw [hc1_eq, hsigM_vc]
                _ = (2 * b ^ 2 * c) * (m * v * sigmaPow b 2) := by ac_rfl
            exact Nat.mul_left_cancel (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by omega))) (by omega)) h1
          have hD2v_2N : D ^ 2 * v < 2 * N := by
            have h2N : 2 * N = c * (c + 1) * sigmaPow b 2 * v := by
              calc 2 * N = 2 * (M * (b ^ 2 * c)) := by rw [hN_Mbc]
                _ = 2 * (m * v * sigmaPow b 2 * (b ^ 2 * c)) := by rw [hM_eq_mv]
                _ = c * (2 * m * b ^ 2) * sigmaPow b 2 * v := by ac_rfl
                _ = c * (c + 1) * sigmaPow b 2 * v := by rw [← hc1_eq]
            have h1 : b ^ 2 * c < sigmaPow b 2 * (c + 1) :=
              Nat.mul_lt_mul_of_lt_of_lt (sigmaPow_gt_pow (by decide : 1 ≤ 2)) (by omega)
            calc D ^ 2 * v = (c * v) * (b ^ 2 * c) := by simp only [D, Nat.pow_two]; ac_rfl
              _ < (c * v) * (sigmaPow b 2 * (c + 1)) :=
                  Nat.mul_lt_mul_of_pos_left h1 (Nat.mul_pos (by omega) hv_pos)
              _ = 2 * N := by rw [h2N]; ac_rfl
          have hT2 : T ^ 2 < 2 * N := by
            calc T ^ 2 = a ^ 2 * D ^ 2 := by simp only [T, D, Nat.mul_pow]; ac_rfl
              _ ≤ v * D ^ 2 := Nat.mul_le_mul_right _ ha2_le_v
              _ = D ^ 2 * v := by ac_rfl
              _ < 2 * N := hD2v_2N
          exact t25_of_t2_lt_2N hperf.1 hT2

end SecondLargestPrime
