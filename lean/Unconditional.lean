import SecondLargestPrime

/-!
# End-to-End Unconditional Prime-Factor Bounds for Odd Perfect Numbers

This module builds directly on `SecondLargestPrime` (pure Lean 4 core + `Init`, zero external
dependencies) to close every remaining hypothesis and establish completely unconditional
statements taking **only** `hperf : IsOddPerfect N`:

1. **Canonical sorted prime factorization:**
   `primeFactors N`, `omega N := (primeFactors N).length`,
   `kthLargestPrime N j` ($P_j(N) = p_{k - j + 1}$), `vp p N`, and `blockProd N L`.
2. **Euler's theorem (`euler_odd_perfect`):**
   Every odd perfect number has a unique prime `q ∈ primeFactors N` with
   `q % 4 = 1 ∧ vp q N % 4 = 1`, while every other prime `p ∈ primeFactors N` has
   `2 ≤ vp p N ∧ vp p N % 2 = 0`.
3. **Unconditional `omega_ge_three` (`3 ≤ omega N`)** without citing Sylvester or Nielsen.
4. **Full unconditional Acquaah–Konyagin (`acquaah_konyagin_unconditional`):**
   `IsOddPerfect N → kthLargestPrime N 1 ^ 3 < 3 * N`.
5. **Unconditional Headline Theorems 1.1, 1.2 (exact sharp constant `C2_sharp`), and 1.3:**
   - `theorem_1_1_second_largest_prime`: `IsOddPerfect N → P₂(N)^21 < 24576 * N^4`
   - `theorem_1_2_top_two_product`:      `IsOddPerfect N → (P₁(N) * P₂(N))^25 < C2_sharp * N^12`
   - `theorem_1_3_jth_largest_prime`:    `IsOddPerfect N → 3 ≤ j → j < omega N → P_j(N)^(4*j+1) < 16*j*(j+1)*N^2 ∧ P_j(N)^(4*j+1) < 2^(4*j+1)*N^2`
-/

namespace SecondLargestPrime

/-! =========================================================================
    PART 1: DECIDABLE PRIMALITY, SORTED PRIME FACTORS, AND VALUATION
    ========================================================================= -/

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

/-- Decidable primality check for `n : Nat`. -/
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

/-- The `j`-th largest prime factor `P_j(n) = p_{k - j + 1}` (1-indexed: `j = 1` is largest,
    intended for `1 ≤ j ≤ omega n`; by `Nat` subtraction, returns the smallest prime if
    `j > omega n` and `0` if `j = 0`). -/
def kthLargestPrime (n j : Nat) : Nat :=
  (primeFactors n)[(primeFactors n).length - j]?.getD 0

theorem mem_primeFactors_iff {n p : Nat} (hn : 0 < n) :
    p ∈ primeFactors n ↔ IsPrime p ∧ p ∣ n := by
  unfold primeFactors
  rw [List.mem_filter, List.mem_range]
  simp only [Bool.and_eq_true, beq_iff_eq, isPrimeBool_iff]
  constructor
  · rintro ⟨_, hp, hmod⟩; exact ⟨hp, Nat.dvd_of_mod_eq_zero hmod⟩
  · rintro ⟨hp, hdvd⟩
    exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hn hdvd), hp, Nat.mod_eq_zero_of_dvd hdvd⟩

/-- Helper: strictly increasing predicate on lists of `Nat`. -/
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

theorem strictlyInc_getElem_lt {L : List Nat} (h : StrictlyInc L)
    {i j : Nat} (hi : i < L.length) (hj : j < L.length) (hij : i < j) :
    L[i] < L[j] := by
  induction L generalizing i j with
  | nil => simp at hi
  | cons a tl ih =>
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        exact strictlyInc_head_lt_mem h (tl[j']'(by simp at hj; omega)) (List.getElem_mem (by simp at hj; omega))
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_succ]
        exact ih (strictlyInc_tail h) (by simp at hi; omega) (by simp at hj; omega) (by omega)

theorem strictlyInc_append_left {L₁ L₂ : List Nat} (h : StrictlyInc (L₁ ++ L₂)) : StrictlyInc L₁ := by
  induction L₁ with
  | nil => trivial
  | cons a tl ih =>
    simp only [List.cons_append] at h
    apply strictlyInc_cons _ (ih (strictlyInc_tail h))
    intro x hx
    exact strictlyInc_head_lt_mem h x (List.mem_append_left L₂ hx)

theorem strictlyInc_append_right {L₁ L₂ : List Nat} (h : StrictlyInc (L₁ ++ L₂)) : StrictlyInc L₂ := by
  induction L₁ with
  | nil => exact h
  | cons _ _ ih => exact ih (strictlyInc_tail h)

theorem strictlyInc_append_lt {L₁ L₂ : List Nat} (h : StrictlyInc (L₁ ++ L₂))
    {x y : Nat} (hx : x ∈ L₁) (hy : y ∈ L₂) : x < y := by
  induction L₁ with
  | nil => simp at hx
  | cons a tl ih =>
    simp only [List.cons_append] at h
    cases hx with
    | head => exact strictlyInc_head_lt_mem h y (List.mem_append_right tl hy)
    | tail _ hxt => exact ih (strictlyInc_tail h) hxt

/-- Computable `p`-adic valuation `vp p n`. -/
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

/-! =========================================================================
    PART 2: PRIME-POWER BLOCK PRODUCTS & FUNDAMENTAL FACTORIZATION
    ========================================================================= -/

/-- Product `∏_{p ∈ L} p^(vp p n)`. -/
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

theorem prime_dvd_blockProd_iff {n q : Nat} {L : List Nat}
    (hq : IsPrime q) (hn : 0 < n)
    (hL : ∀ p ∈ L, IsPrime p ∧ p ∣ n) :
    q ∣ blockProd n L ↔ q ∈ L := by
  induction L with
  | nil =>
    simp only [blockProd, List.not_mem_nil, iff_false]
    intro hd; have := Nat.le_of_dvd (by decide : 0 < 1) hd; have := hq.1; omega
  | cons p rest ih =>
    simp only [blockProd, List.mem_cons]
    have hp := (hL p (List.Mem.head rest)).1
    have hp_dvd := (hL p (List.Mem.head rest)).2
    have hrest : ∀ r ∈ rest, IsPrime r ∧ r ∣ n := fun r hr => hL r (List.Mem.tail p hr)
    constructor
    · intro hd
      rcases prime_dvd_mul hq hd with h1 | h2
      · left; exact prime_dvd_prime_pow hq hp h1
      · right; exact (ih hrest).mp h2
    · intro hmem
      rcases hmem with rfl | hr
      · have hv := vp_pos_of_dvd hq hn hp_dvd
        exact Nat.dvd_trans ⟨q ^ (vp q n - 1), by rw [Nat.mul_comm, ← Nat.pow_succ]; exact congrArg (q ^ ·) (by omega)⟩
          (Nat.dvd_mul_right _ _)
      · exact Nat.dvd_trans ((ih hrest).mpr hr) (Nat.dvd_mul_left _ _)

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

/-- Fundamental Theorem of Arithmetic: every `n > 0` equals `blockProd n (primeFactors n)`. -/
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
    -- Since p ∈ primeFactors n, p^(vp p n) ∣ blockProd n (primeFactors n)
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

/-- Multiplicativity of `sigma` over a `blockProd` of distinct primes. -/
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

/-- Block ratio bound: if `L` is a nonempty nodup list of primes all `≥ R ≥ 2`, then
    `sigma (blockProd n L) * (R - 1)^(L.length) < blockProd n L * R^(L.length)`. -/
theorem blockProd_ratio_lt {n R : Nat} {L : List Nat}
    (hR : 2 ≤ R) (hL_ne : L ≠ []) (hnd : L.Nodup)
    (hL : ∀ p ∈ L, IsPrime p ∧ R ≤ p) :
    sigma (blockProd n L) * (R - 1) ^ L.length < blockProd n L * R ^ L.length := by
  induction L with
  | nil => exact absurd rfl hL_ne
  | cons p rest ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnot, hnd_rest⟩
    have hp := (hL p (List.Mem.head rest)).1
    have hpR := (hL p (List.Mem.head rest)).2
    have hrest : ∀ r ∈ rest, IsPrime r ∧ R ≤ r := fun r hr => hL r (List.Mem.tail p hr)
    cases rest with
    | nil =>
      simp only [blockProd, Nat.mul_one, List.length_singleton, Nat.pow_one]
      exact sigma_prime_pow_ratio_lt hp hR hpR
    | cons q rest' =>
      have hne : q :: rest' ≠ [] := List.cons_ne_nil q rest'
      have h1 : sigma (p ^ vp p n) * (R - 1) ^ 1 < p ^ vp p n * R ^ 1 := by
        simpa using sigma_prime_pow_ratio_lt (a := vp p n) hp hR hpR
      have h2 := ih hne hnd_rest hrest
      have hcop : Nat.gcd (p ^ vp p n) (blockProd n (q :: rest')) = 1 :=
        Nat.Coprime.pow_left (vp p n) (coprime_prime_blockProd hp (fun r hr => (hrest r hr).1) hnot)
      have hmul := block_ratio_mul (Nat.pow_pos (by have := hp.1; omega))
        (blockProd_pos (fun r hr => (hrest r hr).1)) hcop h1 h2
      simp only [blockProd, List.length_cons] at hmul ⊢
      have hlen : 1 + (rest'.length + 1) = rest'.length + 1 + 1 := by omega
      rw [hlen] at hmul; exact hmul

/-! =========================================================================
    PART 3: EULER'S THEOREM FOR ODD PERFECT NUMBERS (`euler_odd_perfect`)
    ========================================================================= -/

/-- If `p % 4 = 1`, then `sigmaPow p a % 4 = (a + 1) % 4`. -/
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
    rw [sigmaPow, Nat.add_mod, ih, hpow]
    omega

/-- If `p % 4 = 3` and `a % 2 = 1`, then `sigmaPow p a % 4 = 0`. -/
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
      have hp2 : p ^ (2 * k + 1 + 1) % 4 = 1 := by
        have hsq : ∀ m, p ^ (2 * m) % 4 = 1 := by
          intro m; induction m with
          | zero => simp
          | succ m' ihm =>
            have h2 : 2 * (m' + 1) = 2 * m' + 1 + 1 := by omega
            rw [h2, Nat.pow_succ, Nat.pow_succ, Nat.mul_mod (p ^ (2 * m') * p), Nat.mul_mod (p ^ (2 * m')), ihm, hp]
        have : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
        rw [this]; exact hsq (k + 1)
      have hp3 : p ^ (2 * k + 1 + 1 + 1) % 4 = 3 := by
        rw [Nat.pow_succ, Nat.mul_mod, hp2, hp]
      rw [Nat.add_mod (sigmaPow p (2 * k + 1) + _), Nat.add_mod (sigmaPow p (2 * k + 1)), ih, hp2, hp3]
  have : a = 2 * (a / 2) + 1 := by omega
  rw [this]; exact hgen (a / 2)

/-- For odd `p`, `sigmaPow p a` is odd iff `a` is even; and `sigmaPow p a % 4 = 2` iff
    `p % 4 = 1 ∧ a % 4 = 1`; otherwise when `a` is odd, `sigmaPow p a % 4 = 0`. -/
theorem sigmaPow_odd_mod4 {p a : Nat} (hp : p % 2 = 1) (ha : a % 2 = 1) :
    (p % 4 = 1 ∧ a % 4 = 1 ∧ sigmaPow p a % 4 = 2) ∨ sigmaPow p a % 4 = 0 := by
  by_cases h1 : p % 4 = 1
  · have hm := sigmaPow_mod4_of_mod4_eq1 h1 a
    by_cases ha1 : a % 4 = 1
    · left; exact ⟨h1, ha1, by omega⟩
    · right; omega
  · have h3 : p % 4 = 3 := by omega
    right; exact sigmaPow_mod4_of_mod4_eq3 h3 ha

/-- Counting mod-4 properties of `L.foldr (fun p acc => sigmaPow p (vp p N) * acc) 1`:
    if every prime in `L` is odd and the product is `≡ 2 (mod 4)`, then there is a UNIQUE
    prime `q ∈ L` with `vp q N % 2 = 1`, moreover `q % 4 = 1 ∧ vp q N % 4 = 1`, and every
    other prime `p ∈ L` has `vp p N % 2 = 0`. -/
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
    · -- a has even exponent => sigmaPow a (vp a N) is odd => S % 4 = 2!
      have hsig_odd : sigmaPow a (vp a N) % 2 = 1 := by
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
    · -- a has odd exponent => must have a % 4 = 1 ∧ vp a N % 4 = 1, and S must be odd!
      have ha_o : vp a N % 2 = 1 := by omega
      rcases sigmaPow_odd_mod4 ha_odd ha_o with ⟨ha4, hva4, hsig2⟩ | hsig0
      · have hS_odd : S % 2 = 1 := by
          rw [Nat.mul_mod, hsig2] at hmod2; omega
        -- Every prime in tl must have even exponent (else 2 ∣ S)!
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

/-- **Euler's Theorem for Odd Perfect Numbers:**
    Every odd perfect number `N` has a unique special prime `q ∈ primeFactors N` with
    `q % 4 = 1 ∧ vp q N % 4 = 1`, while every other prime `p ∈ primeFactors N` has
    `2 ≤ vp p N ∧ vp p N % 2 = 0`. -/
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

/-- Every prime factor of an odd perfect number is `≥ 3` and odd. -/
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

/-- **Unconditional `3 ≤ omega N`:** every odd perfect number has at least 3 distinct prime factors
    (proved directly from `h(Q^a * P^b) < (3/2) * (5/4) = 15/8 < 2`). -/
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

/-! =========================================================================
    PART 4: FULL UNCONDITIONAL ACQUAAH–KONYAGIN (`P₁(N)^3 < 3 * N`)
    ========================================================================= -/

/-- Helper: if every prime in `L` has even valuation in `N`, then `blockProd N L` is a square. -/
theorem blockProd_is_square {N : Nat} {L : List Nat}
    (hpos : ∀ p ∈ L, 0 < p) (hev : ∀ p ∈ L, vp p N % 2 = 0) :
    ∃ w, 0 < w ∧ blockProd N L = w ^ 2 := by
  induction L with
  | nil => exact ⟨1, by decide, by simp [blockProd]⟩
  | cons p rest ih =>
    rcases ih (fun r hr => hpos r (List.Mem.tail p hr)) (fun r hr => hev r (List.Mem.tail p hr)) with ⟨w', hw', hbp⟩
    have hp_pos := hpos p (List.Mem.head rest)
    have hp_ev := hev p (List.Mem.head rest)
    have hexp : vp p N = (vp p N / 2) * 2 := by omega
    refine ⟨p ^ (vp p N / 2) * w', Nat.mul_pos (Nat.pow_pos hp_pos) hw', ?_⟩
    simp only [blockProd, hbp, Nat.mul_pow, ← Nat.pow_mul, ← hexp]

/-- Helper: for a prime `p` and `n = p^a * m` with `gcd(p^a, m) = 1`, `vp p n = a`. -/
theorem vp_of_exact_pow {p a m : Nat} (hp : IsPrime p) (hm : 0 < m) (hnd : ¬ p ∣ m) :
    vp p (p ^ a * m) = a := by
  have hn : 0 < p ^ a * m := Nat.mul_pos (Nat.pow_pos (by have := hp.1; omega)) hm
  apply vp_unique hp hn (Nat.dvd_mul_right _ _)
  intro ⟨k, hk⟩
  apply hnd
  have h1 : p ^ a * m = p ^ a * (p * k) := by
    calc p ^ a * m = p ^ (a + 1) * k := hk
      _ = p ^ a * (p * k) := by rw [Nat.pow_succ]; ac_rfl
  exact ⟨k, Nat.mul_left_cancel (Nat.pow_pos (by have := hp.1; omega)) h1⟩

/-- Helper: if `p^m ∣ A * B` and `c = min m (vp p A)` (with `A > 0`), then `p^(m - c) ∣ B`. -/
theorem pow_sub_min_vp_dvd {p m A B : Nat} (hp : IsPrime p) (hA : 0 < A)
    (hdvd : p ^ m ∣ A * B) : p ^ (m - min m (vp p A)) ∣ B := by
  by_cases hle : m ≤ vp p A
  · have : m - min m (vp p A) = 0 := by omega
    rw [this, Nat.pow_zero]; exact Nat.one_dvd B
  · have hmin : min m (vp p A) = vp p A := by omega
    rw [hmin]
    rcases vp_pow_dvd hp hA with ⟨A', hA'⟩
    have hndA' : ¬ p ∣ A' := by
      intro ⟨t, ht⟩
      apply vp_not_pow_succ_dvd hp hA
      refine ⟨t, ?_⟩
      calc A = p ^ vp p A * A' := hA'
        _ = p ^ vp p A * (p * t) := congrArg (p ^ vp p A * ·) ht
        _ = p ^ (vp p A + 1) * t := by rw [Nat.pow_succ]; ac_rfl
    have hcop : Nat.gcd (p ^ (m - vp p A)) A' = 1 :=
      Nat.Coprime.pow_left _ (prime_coprime_of_not_dvd hp hndA')
    have hdiv' : p ^ (m - vp p A) ∣ A' * B := by
      rcases hdvd with ⟨k, hk⟩
      have hmul : p ^ vp p A * (A' * B) = p ^ vp p A * (p ^ (m - vp p A) * k) := by
        calc p ^ vp p A * (A' * B) = (p ^ vp p A * A') * B := by ac_rfl
          _ = A * B := by rw [← hA']
          _ = p ^ m * k := hk
          _ = p ^ (vp p A + (m - vp p A)) * k := by rw [Nat.add_sub_cancel' (by omega)]
          _ = p ^ vp p A * (p ^ (m - vp p A) * k) := by rw [Nat.pow_add]; ac_rfl
      exact ⟨k, Nat.mul_left_cancel (Nat.pow_pos (by have := hp.1; omega)) hmul⟩
    exact Nat.Coprime.dvd_of_dvd_mul_left hcop hdiv'

/-- **Full Unconditional Acquaah–Konyagin Theorem (Lemma 2.2):**
    For EVERY odd perfect number `N` and EVERY prime `P ∈ primeFactors N`
    (in particular `P = P₁(N)`), `P^3 < 3 * N`. -/
theorem acquaah_konyagin_unconditional {N P : Nat} (hperf : IsOddPerfect N)
    (hP_mem : P ∈ primeFactors N) : P ^ 3 < 3 * N := by
  have ⟨hP, hP_odd, hP3⟩ := odd_prime_of_mem_primeFactors hperf hP_mem
  have hP_dvd : P ∣ N := ((mem_primeFactors_iff hperf.1).mp hP_mem).2
  rcases euler_odd_perfect hperf with ⟨q, hq_mem, _, hvq4, heuler_rest⟩
  by_cases hPq : P ≠ q
  · -- Nonspecial prime: P^(2b) ∥ N (2 ≤ aP even) => P^3 < P^4 ≤ P^(2*aP) < P^aP * sigma(P^aP) ≤ 2*N < 3*N!
    have ⟨haP2, _⟩ := heuler_rest P hP_mem hPq
    rcases extract_prime_pow hP hperf.1 hP_dvd with ⟨aP, M, _, hM, hfac, hcop, hnd⟩
    have haP_eq : vp P N = aP := by rw [hfac]; exact vp_of_exact_pow hP hM hnd
    have haP_ge2 : 2 ≤ aP := by omega
    have hdiv : P ^ aP * sigmaPow P aP ∣ 2 * N := by
      have hd1 : P ^ aP ∣ 2 * N := ⟨2 * M, by rw [hfac]; ac_rfl⟩
      have hd2 : sigmaPow P aP ∣ 2 * N := by
        have hsig : sigma N = sigma (P ^ aP) * sigma M := by
          rw [hfac]; exact sigma_mul_coprime (Nat.pow_pos (by omega)) hM hcop
        rw [sigma_prime_pow hP aP, hperf.2.2] at hsig
        exact ⟨sigma M, hsig⟩
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (coprime_prime_pow_sigmaPow hP aP) hd1 hd2
    have hle := Nat.le_of_dvd (by have := hperf.1; omega) hdiv
    have hP3_lt : P ^ 3 < P ^ aP * sigmaPow P aP := by
      have hP2_le : P ^ 2 ≤ P ^ aP := Nat.pow_le_pow_right (by omega) haP_ge2
      calc P ^ 3 < P ^ 4 := Nat.pow_lt_pow_right (by omega) (by decide)
        _ = P ^ 2 * P ^ 2 := by rw [← Nat.pow_add]
        _ ≤ P ^ aP * P ^ aP := Nat.mul_le_mul hP2_le hP2_le
        _ < P ^ aP * sigmaPow P aP := Nat.mul_lt_mul_of_pos_left (sigmaPow_gt_pow (by omega)) (Nat.pow_pos (by omega))
    omega
  · -- Special prime P = q: either vp P N ≥ 5 (giving P^5 ≤ N) or vp P N = 1 (Acquaah–Konyagin α = 1)!
    have hEq : P = q := by by_cases h : P = q; (· exact h); exact absurd h hPq
    subst hEq
    by_cases hv5 : 5 ≤ vp P N
    · have hle : P ^ 5 ≤ N :=
        Nat.le_trans (Nat.pow_le_pow_right (by omega) hv5) (Nat.le_of_dvd hperf.1 (vp_pow_dvd hP hperf.1))
      have hlt : P ^ 3 < P ^ 5 := Nat.pow_lt_pow_right (by omega) (by decide)
      omega
    · have hv1 : vp P N = 1 := by omega
      -- Extract P^1 ∥ N: N = P * M with gcd(P, M) = 1.
      rcases extract_prime_pow hP hperf.1 hP_dvd with ⟨aP, M, _, hM, hfacM, hcopPM, hndPM⟩
      have haP1 : aP = 1 := by
        have := vp_of_exact_pow (a := aP) hP hM hndPM; rw [← hfacM] at this; omega
      subst haP1; simp only [Nat.pow_one] at hfacM hcopPM
      have hsig_NM : sigma N = (P + 1) * sigma M := by
        rw [hfacM, sigma_mul_coprime (by omega) hM hcopPM, sigma_prime hP]
      have hP_nd_P1 : ¬ P ∣ P + 1 := fun h => by
        have := (Nat.dvd_add_right (Nat.dvd_refl P)).mp h
        have := Nat.le_of_dvd (by decide : 0 < 1) this; omega
      have hP_dvd_sigM : P ∣ sigma M := by
        have h1 : P ∣ (P + 1) * sigma M := ⟨2 * M, by rw [← hsig_NM, hperf.2.2, hfacM]; ac_rfl⟩
        exact Nat.Coprime.dvd_of_dvd_mul_left (prime_coprime_of_not_dvd hP hP_nd_P1) h1
      -- Extract prime-power component p^m ∥ M with P ∣ sigmaPow p m:
      rcases component_extract_prime hP hM hP_dvd_sigM with
        ⟨p, m, W, hp, hm, hW, hMW, hcopWp, hndpW, hP_sigp⟩
      have hp_ne_P : p ≠ P := by
        intro heq; subst heq; apply hndPM
        rw [hMW]
        exact Nat.dvd_trans ⟨p ^ (m - 1), by rw [Nat.mul_comm, ← Nat.pow_succ]; exact congrArg (p ^ ·) (by omega)⟩
          (Nat.dvd_mul_left _ _)
      have hp_dvd_N : p ∣ N := by
        rw [hfacM, hMW]
        have hp_pm : p ∣ p ^ m := ⟨p ^ (m - 1), by rw [Nat.mul_comm, ← Nat.pow_succ]; exact congrArg (p ^ ·) (by omega)⟩
        exact Nat.dvd_trans hp_pm (Nat.dvd_trans (Nat.dvd_mul_left _ W) (Nat.dvd_mul_left _ P))
      have hp_mem : p ∈ primeFactors N := (mem_primeFactors_iff hperf.1).mpr ⟨hp, hp_dvd_N⟩
      have ⟨_, hp_odd, hp3⟩ := odd_prime_of_mem_primeFactors hperf hp_mem
      have hm_eq : vp p N = m := by
        have hfac_p : N = p ^ m * (P * W) := by rw [hfacM, hMW]; ac_rfl
        have hnd_pPW : ¬ p ∣ P * W := by
          intro hd; rcases prime_dvd_mul hp hd with h1 | h2
          · exact hp_ne_P (prime_dvd_prime hp hP h1)
          · exact hndpW h2
        rw [hfac_p]; exact vp_of_exact_pow hp (Nat.mul_pos (by omega) hW) hnd_pPW
      have hm_ev : m % 2 = 0 := by have := (heuler_rest p hp_mem hp_ne_P).2; omega
      -- Every prime dividing W has even valuation in N (hence in W), so W = w^2!
      have hW_sq : ∃ w, 0 < w ∧ W = w ^ 2 := by
        have hW_eq := eq_blockProd_primeFactors hW
        have hW_ev : ∀ r ∈ primeFactors W, vp r W % 2 = 0 := by
          intro r hr
          have ⟨hrp, hrW⟩ := (mem_primeFactors_iff hW).mp hr
          have hr_dvd_N : r ∣ N := by rw [hfacM, hMW]; exact Nat.dvd_trans hrW (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _))
          have hr_ne_P : r ≠ P := fun heq => hndPM (by rw [hMW, ← heq]; exact Nat.dvd_trans hrW (Nat.dvd_mul_right _ _))
          have hr_ne_p : r ≠ p := fun heq => hndpW (heq ▸ hrW)
          have hvp_eq : vp r N = vp r W := by
            rcases extract_prime_pow hrp hW hrW with ⟨e, W', _, hW', hWW', _, hndrW'⟩
            have h1 : vp r W = e := by rw [hWW']; exact vp_of_exact_pow hrp hW' hndrW'
            have h2 : vp r N = e := by
              have hN' : N = r ^ e * (P * p ^ m * W') := by rw [hfacM, hMW, hWW']; ac_rfl
              have hnd' : ¬ r ∣ P * p ^ m * W' := by
                intro hd
                rcases prime_dvd_mul hrp hd with h12 | h3
                · rcases prime_dvd_mul hrp h12 with h1' | h2'
                  · exact hr_ne_P (prime_dvd_prime hrp hP h1')
                  · exact hr_ne_p (prime_dvd_prime_pow hrp hp h2')
                · exact hndrW' h3
              rw [hN']; exact vp_of_exact_pow hrp (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) hW') hnd'
            omega
          have hr_mem : r ∈ primeFactors N := (mem_primeFactors_iff hperf.1).mpr ⟨hrp, hr_dvd_N⟩
          have := (heuler_rest r hr_mem hr_ne_P).2; omega
        rcases blockProd_is_square (fun r hr => by have := ((mem_primeFactors_iff hW).mp hr).1.1; omega) hW_ev with ⟨w, hw, hbp⟩
        exact ⟨w, hw, by rw [hW_eq, hbp]⟩
      rcases hW_sq with ⟨w, hw, rfl⟩
      -- Write sigmaPow p m = u * P (u odd since m is even).
      rcases hP_sigp with ⟨u, hu⟩
      have hsigp_eq : sigmaPow p m = u * P := by rw [hu, Nat.mul_comm]
      have hu_odd : u % 2 = 1 := by
        have hodd_sig : sigmaPow p m % 2 = 1 := by
          have h := sigmaPow_even_odd hp_odd (m / 2)
          have : 2 * (m / 2) = m := by omega
          rw [this] at h; exact h
        rw [hsigp_eq, Nat.mul_mod, hP_odd] at hodd_sig; omega
      -- Set c = min m (vp p (P + 1)); then c ≤ m, p^c ∣ P + 1, and p^(m - c) ∣ sigma(w^2)!
      let c := min m (vp p (P + 1))
      have hcm : c ≤ m := Nat.min_le_left m (vp p (P + 1))
      have hdvd_q1 : p ^ c ∣ P + 1 := by
        have hcle : c ≤ vp p (P + 1) := Nat.min_le_right m (vp p (P + 1))
        exact Nat.dvd_trans ⟨p ^ (vp p (P + 1) - c), by rw [← Nat.pow_add, Nat.add_sub_cancel' hcle]⟩
          (vp_pow_dvd hp (by omega))
      have hpm_dvd : p ^ m ∣ (P + 1) * sigma (w ^ 2) := by
        have hsig_full : (P + 1) * sigmaPow p m * sigma (w ^ 2) = 2 * (P * p ^ m * w ^ 2) := by
          have h1 := sigma_mul_coprime (Nat.pow_pos (by omega : 0 < w)) (Nat.pow_pos (by omega : 0 < p)) hcopWp
          rw [sigma_prime_pow hp m] at h1
          calc (P + 1) * sigmaPow p m * sigma (w ^ 2)
              = (P + 1) * (sigma (w ^ 2) * sigmaPow p m) := by ac_rfl
            _ = (P + 1) * sigma M := by rw [← h1, ← hMW]
            _ = sigma N := hsig_NM.symm
            _ = 2 * N := hperf.2.2
            _ = 2 * (P * p ^ m * w ^ 2) := by rw [hfacM, hMW]; ac_rfl
        have hdiv_all : p ^ m ∣ sigmaPow p m * ((P + 1) * sigma (w ^ 2)) :=
          ⟨2 * P * w ^ 2, by
            calc sigmaPow p m * ((P + 1) * sigma (w ^ 2))
                = (P + 1) * sigmaPow p m * sigma (w ^ 2) := by ac_rfl
              _ = 2 * (P * p ^ m * w ^ 2) := hsig_full
              _ = p ^ m * (2 * P * w ^ 2) := by ac_rfl⟩
        exact Nat.Coprime.dvd_of_dvd_mul_left (coprime_prime_pow_sigmaPow hp m) hdiv_all
      have hpm_c_dvd : p ^ (m - c) ∣ sigma (w ^ 2) :=
        pow_sub_min_vp_dvd hp (by omega) hpm_dvd
      rcases hpm_c_dvd with ⟨v, hv⟩
      have hcop_Pw : Nat.gcd P (w ^ 2) = 1 :=
        (Nat.coprime_mul_iff_right.mp (hMW ▸ hcopPM)).1
      exact acquaah_konyagin_alpha1 hperf hP hP3 hp hp3 hw
        (by rw [hfacM, hMW]; ac_rfl) (fun heq => hp_ne_P heq.symm)
        hcop_Pw (Nat.Coprime.symm hcopWp) hsigp_eq hu_odd hcm hdvd_q1 (by rw [hv, Nat.mul_comm])

/-! =========================================================================
    PART 5: COMPLETELY UNCONDITIONAL HEADLINE THEOREMS 1.1, 1.2, AND 1.3
    ========================================================================= -/

/-- Helper: splitting a list `L` of length `k ≥ j` into `L.take (k - j)` and `L.drop (k - j)`. -/
theorem split_top_j {N j : Nat} (hperf : IsOddPerfect N) (hj : 1 ≤ j) (hj_lt : j < omega N) :
    let L := primeFactors N
    let k := L.length
    let L_lo := L.take (k - j)
    let L_hi := L.drop (k - j)
    let M := blockProd N L_lo
    let S := blockProd N L_hi
    let R := kthLargestPrime N j
    3 ≤ R ∧ 1 < M ∧ 1 < S ∧ N = M * S ∧ Nat.gcd M S = 1 ∧
      (∀ p, IsPrime p → p ∣ S → R ≤ p) ∧
      (∀ r, IsPrime r → r ∣ M → r < R) ∧
      sigma S * (R - 1) ^ j < S * R ^ j ∧
      R ^ (2 * j - 1) ≤ S := by
  intro L k L_lo L_hi M S R
  have hk_gt : j < k := hj_lt
  have hinc : StrictlyInc L := strictlyInc_primeFactors N
  have hsplit : L_lo ++ L_hi = L := List.take_append_drop (k - j) L
  have hL_all : ∀ p ∈ L, IsPrime p ∧ p ∣ N := fun p hp => (mem_primeFactors_iff hperf.1).mp hp
  have hlo_sub : ∀ p ∈ L_lo, p ∈ L := fun p hp => hsplit ▸ List.mem_append_left L_hi hp
  have hhi_sub : ∀ p ∈ L_hi, p ∈ L := fun p hp => hsplit ▸ List.mem_append_right L_lo hp
  have hR_eq : R = L[k - j]'(by omega) := by
    change (L[k - j]?).getD 0 = L[k - j]'(by omega)
    rw [List.getElem?_eq_getElem (by omega)]; rfl
  have hR_mem : R ∈ L := by rw [hR_eq]; exact List.getElem_mem (by omega)
  have ⟨hRp, _, hR3⟩ := odd_prime_of_mem_primeFactors hperf hR_mem
  have hlen_hi : L_hi.length = j := by simp [L_hi, k]; omega
  have hlen_lo : L_lo.length = k - j := by simp [L_lo, k]
  -- First element of L_hi is R!
  have hhi_head : ∃ rest, L_hi = R :: rest := by
    cases h : L_hi with
    | nil => simp [h] at hlen_hi; omega
    | cons a rest =>
      have ha : a = L[k - j]'(by omega) := by
        have h0 : L_hi[0]'(by rw [h]; simp) = a := by simp [h]
        rw [← h0]; simp [L_hi]
      exact ⟨rest, by rw [hR_eq, ← ha]⟩
  -- Every element of L_hi is ≥ R; every element of L_lo is < R:
  have hhi_ge_R : ∀ p ∈ L_hi, R ≤ p := by
    rcases hhi_head with ⟨rest, hhi_eq⟩
    intro p hp
    rw [hhi_eq] at hp
    cases hp with
    | head => exact Nat.le_refl R
    | tail _ hpt =>
      have hinc_hi : StrictlyInc (R :: rest) := hhi_eq ▸ strictlyInc_append_right (hsplit.symm ▸ hinc)
      exact Nat.le_of_lt (strictlyInc_head_lt_mem hinc_hi p hpt)
  have hlo_lt_R : ∀ r ∈ L_lo, r < R := by
    rcases hhi_head with ⟨rest, hhi_eq⟩
    intro r hr
    exact strictlyInc_append_lt (hsplit.symm ▸ hinc) hr (by rw [hhi_eq]; exact List.Mem.head rest)
  have hdisj : ∀ p ∈ L_lo, p ∉ L_hi := fun p hp hph => by
    have := hlo_lt_R p hp; have := hhi_ge_R p hph; omega
  have hfac : N = M * S := by
    calc N = blockProd N L := eq_blockProd_primeFactors hperf.1
      _ = blockProd N (L_lo ++ L_hi) := by rw [hsplit]
      _ = M * S := blockProd_append N L_lo L_hi
  have hcop : Nat.gcd M S = 1 :=
    coprime_blockProd_disjoint (fun p hp => (hL_all p (hlo_sub p hp)).1)
      (fun p hp => (hL_all p (hhi_sub p hp)).1) hdisj
  have hM_gt1 : 1 < M := by
    cases h : L_lo with
    | nil => simp [h] at hlen_lo; omega
    | cons a rest =>
      have ha_mem := hlo_sub a (by rw [h]; exact List.Mem.head rest)
      have ⟨hap, _, ha3⟩ := odd_prime_of_mem_primeFactors hperf ha_mem
      have hva := vp_pos_of_dvd hap hperf.1 (hL_all a ha_mem).2
      have hrest_pos := blockProd_pos (n := N) (fun r hr => (hL_all r (hlo_sub r (by rw [h]; exact List.Mem.tail a hr))).1)
      have ha_pow : 3 ≤ a ^ vp a N := by
        calc 3 ≤ a := ha3
          _ = a ^ 1 := (Nat.pow_one a).symm
          _ ≤ a ^ vp a N := Nat.pow_le_pow_right (by omega) hva
      have hM_eq : M = a ^ vp a N * blockProd N rest := by simp only [M, h, blockProd]
      rw [hM_eq]
      calc 1 < 3 := by decide
        _ ≤ a ^ vp a N * 1 := by omega
        _ ≤ a ^ vp a N * blockProd N rest := Nat.mul_le_mul_left _ hrest_pos
  have hS_ge : ∀ p, IsPrime p → p ∣ S → R ≤ p := fun p hp hd =>
    hhi_ge_R p ((prime_dvd_blockProd_iff hp hperf.1 (fun r hr => hL_all r (hhi_sub r hr))).mp hd)
  have hM_lt : ∀ r, IsPrime r → r ∣ M → r < R := fun r hr hd =>
    hlo_lt_R r ((prime_dvd_blockProd_iff hr hperf.1 (fun x hx => hL_all x (hlo_sub x hx))).mp hd)
  have hS_rat : sigma S * (R - 1) ^ j < S * R ^ j := by
    have hhi_ne : L_hi ≠ [] := by rcases hhi_head with ⟨rest, heq⟩; rw [heq]; exact List.cons_ne_nil _ _
    have hnd_hi : L_hi.Nodup := strictlyInc_nodup (strictlyInc_append_right (hsplit.symm ▸ hinc))
    have h := blockProd_ratio_lt (n := N) (by omega : 2 ≤ R) hhi_ne hnd_hi
      (fun p hp => ⟨(hL_all p (hhi_sub p hp)).1, hhi_ge_R p hp⟩)
    rw [hlen_hi] at h; exact h
  -- Lower bound R^(2*j - 1) ≤ S via Euler's theorem (at most one prime in L_hi has odd exponent):
  have hS_lb : R ^ (2 * j - 1) ≤ S := by
    rcases euler_odd_perfect hperf with ⟨q, _, _, hvq4, heuler_rest⟩
    have hvq1 : 1 ≤ vp q N := by omega
    have hgen : ∀ l : List Nat, l.Nodup → (∀ p ∈ l, p ∈ L ∧ R ≤ p) →
        (if q ∈ l then R ^ (2 * l.length - 1) else R ^ (2 * l.length)) ≤ blockProd N l := by
      intro l; induction l with
      | nil => intro _ _; simp [blockProd]
      | cons a tl ih =>
        intro hnd hall
        rcases List.nodup_cons.mp hnd with ⟨hnot, hnd_tl⟩
        have ha_mem := (hall a (List.Mem.head tl)).1
        have ha_geR := (hall a (List.Mem.head tl)).2
        have hih := ih hnd_tl (fun r hr => hall r (List.Mem.tail a hr))
        simp only [blockProd, List.length_cons]
        by_cases haq : a = q
        · subst haq
          have ha_not_tl : a ∉ tl := hnot
          simp only [List.mem_cons, true_or, ↓reduceIte, ha_not_tl] at hih ⊢
          have ha_pow : R ≤ a ^ vp a N := by
            calc R ≤ a := ha_geR
              _ = a ^ 1 := (Nat.pow_one a).symm
              _ ≤ a ^ vp a N := Nat.pow_le_pow_right (by omega) hvq1
          have hexp : 2 * (tl.length + 1) - 1 = 1 + 2 * tl.length := by omega
          rw [hexp, Nat.pow_add, Nat.pow_one]
          exact Nat.mul_le_mul ha_pow hih
        · have ha_ev : 2 ≤ vp a N := (heuler_rest a ha_mem haq).1
          have ha_pow : R ^ 2 ≤ a ^ vp a N := by
            calc R ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left ha_geR 2
              _ ≤ a ^ vp a N := Nat.pow_le_pow_right (by omega) ha_ev
          by_cases hqt : q ∈ tl
          · have hq_in : q ∈ a :: tl := List.Mem.tail a hqt
            simp only [hq_in, hqt, ↓reduceIte] at hih ⊢
            have htl_pos : 1 ≤ tl.length := by
              cases tl with | nil => simp at hqt | cons _ _ => simp
            have hexp : 2 * (tl.length + 1) - 1 = 2 + (2 * tl.length - 1) := by omega
            rw [hexp, Nat.pow_add]
            exact Nat.mul_le_mul ha_pow hih
          · have hq_out : q ∉ a :: tl := by
              intro hm; cases hm with | head => exact haq rfl | tail _ ht => exact hqt ht
            simp only [hq_out, hqt, ↓reduceIte] at hih ⊢
            have hexp : 2 * (tl.length + 1) = 2 + 2 * tl.length := by omega
            rw [hexp, Nat.pow_add]
            exact Nat.mul_le_mul ha_pow hih
    have hnd_hi : L_hi.Nodup := strictlyInc_nodup (strictlyInc_append_right (hsplit.symm ▸ hinc))
    have hres := hgen L_hi hnd_hi (fun p hp => ⟨hhi_sub p hp, hhi_ge_R p hp⟩)
    rw [hlen_hi] at hres
    by_cases hq_hi : q ∈ L_hi
    · simp only [hq_hi, ↓reduceIte] at hres; exact hres
    · simp only [hq_hi, ↓reduceIte] at hres
      exact Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hres
  have hS_gt1 : 1 < S := by
    have : 3 ≤ R ^ (2 * j - 1) := by
      calc 3 ≤ R := hR3
        _ = R ^ 1 := (Nat.pow_one R).symm
        _ ≤ R ^ (2 * j - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  exact ⟨hR3, hM_gt1, hS_gt1, hfac, hcop, hS_ge, hM_lt, hS_rat, hS_lb⟩

/-- **Unconditional Theorem 1.1 & Theorem 1.2 (with `C2_sharp = 2^11 * 3 * 1536^3`):**
    For EVERY odd perfect number `N`, with zero additional hypotheses:
      `P₂(N)^21 < 24576 * N^4`   AND   `(P₁(N) * P₂(N))^25 < C2_sharp * N^12`. -/
theorem theorems_1_1_and_1_2_unconditional {N : Nat} (hperf : IsOddPerfect N) :
    kthLargestPrime N 2 ^ 21 < 24576 * N ^ 4 ∧
    (kthLargestPrime N 1 * kthLargestPrime N 2) ^ 25 < C2_sharp * N ^ 12 := by
  have hk3 : 3 ≤ omega N := omega_ge_three hperf
  let L := primeFactors N
  let k := L.length
  let Q := kthLargestPrime N 2
  let P := kthLargestPrime N 1
  have hk_ge3 : 3 ≤ k := hk3
  have hinc : StrictlyInc L := strictlyInc_primeFactors N
  have hL_all : ∀ p ∈ L, IsPrime p ∧ p ∣ N := fun p hp => (mem_primeFactors_iff hperf.1).mp hp
  have hQ_eq : Q = L[k - 2]'(by omega) := by
    change (L[k - 2]?).getD 0 = L[k - 2]'(by omega)
    rw [List.getElem?_eq_getElem (by omega)]; rfl
  have hP_eq : P = L[k - 1]'(by omega) := by
    change (L[k - 1]?).getD 0 = L[k - 1]'(by omega)
    rw [List.getElem?_eq_getElem (by omega)]; rfl
  have hQ_mem : Q ∈ L := by rw [hQ_eq]; exact List.getElem_mem (by omega)
  have hP_mem : P ∈ L := by rw [hP_eq]; exact List.getElem_mem (by omega)
  have ⟨hQp, _, hQ3⟩ := odd_prime_of_mem_primeFactors hperf hQ_mem
  have ⟨hPp, _, _⟩ := odd_prime_of_mem_primeFactors hperf hP_mem
  have hQP : Q < P := by
    rw [hQ_eq, hP_eq]; exact strictlyInc_getElem_lt hinc (by omega) (by omega) (by omega)
  -- Split L = L_lo ++ [Q, P]:
  let L_lo := L.take (k - 2)
  let L_hi := L.drop (k - 2)
  have hsplit : L_lo ++ L_hi = L := List.take_append_drop (k - 2) L
  have hlen_hi : L_hi.length = 2 := by simp [L_hi, k]; omega
  have hhi_eq : L_hi = [Q, P] := by
    cases h1 : L_hi with
    | nil => simp [h1] at hlen_hi
    | cons a tl1 =>
      cases h2 : tl1 with
      | nil => simp [h1, h2] at hlen_hi
      | cons b tl2 =>
        cases h3 : tl2 with
        | cons _ _ => simp [h1, h2, h3] at hlen_hi
        | nil =>
          have ha : a = L[k - 2]'(by omega) := by
            have : L_hi[0]'(by rw [h1]; simp) = a := by simp [h1]
            rw [← this]; simp [L_hi]
          have hb : b = L[k - 1]'(by omega) := by
            have : L_hi[1]'(by rw [h1, h2]; simp) = b := by simp [h1, h2]
            rw [← this]; simp only [L_hi, List.getElem_drop]
            have hidx : k - 2 + 1 = k - 1 := by omega
            congr 1
          rw [hQ_eq, hP_eq, ha, hb]
  let M := blockProd N L_lo
  have hlo_sub : ∀ p ∈ L_lo, p ∈ L := fun p hp => hsplit ▸ List.mem_append_left L_hi hp
  have hM_pos : 0 < M := blockProd_pos (fun p hp => (hL_all p (hlo_sub p hp)).1)
  have hfac : N = M * (Q ^ vp Q N * P ^ vp P N) := by
    calc N = blockProd N L := eq_blockProd_primeFactors hperf.1
      _ = blockProd N (L_lo ++ [Q, P]) := by rw [← hhi_eq, hsplit]
      _ = M * blockProd N [Q, P] := blockProd_append N L_lo [Q, P]
      _ = M * (Q ^ vp Q N * P ^ vp P N) := by simp [blockProd]
  have hM_lt : ∀ r, IsPrime r → r ∣ M → r < Q := by
    intro r hr hd
    have hrm := (prime_dvd_blockProd_iff hr hperf.1 (fun x hx => hL_all x (hlo_sub x hx))).mp hd
    exact strictlyInc_append_lt (hsplit.symm ▸ hinc) hrm (by rw [hhi_eq]; exact List.Mem.head [P])
  have hcop_MQ : Nat.gcd M (Q ^ vp Q N) = 1 :=
    Nat.Coprime.symm (Nat.Coprime.pow_left _ (coprime_prime_blockProd hQp
      (fun p hp => (hL_all p (hlo_sub p hp)).1) (fun h => by have := strictlyInc_append_lt (hsplit.symm ▸ hinc) h (by rw [hhi_eq]; exact List.Mem.head [P]); omega)))
  have hcop_MP : Nat.gcd M (P ^ vp P N) = 1 :=
    Nat.Coprime.symm (Nat.Coprime.pow_left _ (coprime_prime_blockProd hPp
      (fun p hp => (hL_all p (hlo_sub p hp)).1) (fun h => by have := strictlyInc_append_lt (hsplit.symm ▸ hinc) h (by rw [hhi_eq]; exact List.Mem.tail Q (List.Mem.head [])); omega)))
  have heuler : (vp Q N % 4 = 1 ∧ 2 ≤ vp P N ∧ vp P N % 2 = 0) ∨
      (vp P N % 4 = 1 ∧ 2 ≤ vp Q N ∧ vp Q N % 2 = 0) ∨
      (2 ≤ vp Q N ∧ vp Q N % 2 = 0 ∧ 2 ≤ vp P N ∧ vp P N % 2 = 0) := by
    rcases euler_odd_perfect hperf with ⟨q, _, _, hvq4, hrest⟩
    by_cases hQq : Q = q
    · left; subst hQq
      have ⟨h2, hev⟩ := hrest P hP_mem (by omega)
      exact ⟨hvq4, h2, hev⟩
    · by_cases hPq : P = q
      · right; left; subst hPq
        have ⟨h2, hev⟩ := hrest Q hQ_mem (by omega)
        exact ⟨hvq4, h2, hev⟩
      · right; right
        have ⟨h2Q, hevQ⟩ := hrest Q hQ_mem hQq
        have ⟨h2P, hevP⟩ := hrest P hP_mem hPq
        exact ⟨h2Q, hevQ, h2P, hevP⟩
  have hP3_3N : P ^ 3 < 3 * N := acquaah_konyagin_unconditional hperf hP_mem
  exact second_largest_and_product_bounds hperf hQp hQ3 hPp hQP hM_pos hfac hcop_MQ hcop_MP hM_lt heuler hP3_3N

/-- **Unconditional Theorem 1.1:** `P₂(N)^21 < 24576 * N^4` for every odd perfect number `N`. -/
theorem theorem_1_1_second_largest_prime {N : Nat} (hperf : IsOddPerfect N) :
    kthLargestPrime N 2 ^ 21 < 24576 * N ^ 4 :=
  (theorems_1_1_and_1_2_unconditional hperf).1

/-- **Unconditional Theorem 1.2 (`C2_sharp = 2^11 * 3 * 1536^3`):**
    `(P₁(N) * P₂(N))^25 < C2_sharp * N^12` for every odd perfect number `N`. -/
theorem theorem_1_2_top_two_product {N : Nat} (hperf : IsOddPerfect N) :
    (kthLargestPrime N 1 * kthLargestPrime N 2) ^ 25 < C2_sharp * N ^ 12 :=
  (theorems_1_1_and_1_2_unconditional hperf).2

/-- **Legacy Quadratic-Gap Bound (all `3 ≤ j < ω(N)`):**
    Superseded by the linear-gap Theorem 1.3 (`theorem_1_3_linear_jth_largest_prime` in `TopThreeAndLinear.lean`).
    For every odd perfect number `N` and every integer `j` with `3 ≤ j < ω(N)`,
      `P_j(N)^(4*j + 1) < 16 * j * (j + 1) * N^2`  AND  `P_j(N)^(4*j + 1) < 2^(4*j + 1) * N^2`. -/
theorem theorem_1_3_jth_largest_prime {N j : Nat} (hperf : IsOddPerfect N)
    (hj : 3 ≤ j) (hj_lt : j < omega N) :
    kthLargestPrime N j ^ (4 * j + 1) < 16 * j * (j + 1) * N ^ 2 ∧
    kthLargestPrime N j ^ (4 * j + 1) < 2 ^ (4 * j + 1) * N ^ 2 := by
  have ⟨hR3, hM, hS, hfac, hcop, hS_ge, hM_lt, hS_rat, hS_lb⟩ :=
    split_top_j hperf (by omega : 1 ≤ j) hj_lt
  have h1 := jth_largest_prime_bound hperf hj hR3 hM hS hfac hcop hS_ge hM_lt hS_rat hS_lb
  have h2 : 16 * j * (j + 1) * N ^ 2 < 2 ^ (4 * j + 1) * N ^ 2 :=
    Nat.mul_lt_mul_of_pos_right (coeff_lt_two_pow hj) (Nat.pow_pos hperf.1)
  exact ⟨h1, Nat.lt_trans h1 h2⟩

/-- **Legacy Specialization (`j = 3`):** `P₃(N)^13 < 192 * N^2` whenever `ω(N) ≥ 4`
    (superseded by `TopThreeAndLinear.theorem_1_3_third_largest_linear`: `P₃(N)^7 < 24 * N`). -/
theorem theorem_1_3_third_largest {N : Nat} (hperf : IsOddPerfect N) (h4 : 4 ≤ omega N) :
    kthLargestPrime N 3 ^ 13 < 192 * N ^ 2 := by
  have := (theorem_1_3_jth_largest_prime hperf (by decide : 3 ≤ 3) (by omega)).1
  simpa using this

/-- **Legacy Specialization (`j = 4`):** `P₄(N)^17 < 320 * N^2` whenever `ω(N) ≥ 5`
    (superseded by `TopThreeAndLinear.theorem_1_3_fourth_largest_linear`: `P₄(N)^9 < 32 * N`). -/
theorem theorem_1_3_fourth_largest {N : Nat} (hperf : IsOddPerfect N) (h5 : 5 ≤ omega N) :
    kthLargestPrime N 4 ^ 17 < 320 * N ^ 2 := by
  have := (theorem_1_3_jth_largest_prime hperf (by decide : 3 ≤ 4) (by omega)).1
  simpa using this

end SecondLargestPrime
