/-
Production run 001 — formal component.

Object model (order `n`, 0-based indices), following S. D. Kominers,
"Euler magic matrices" (arXiv:2607.19416v1), Definition 1.1:

  `M : Fin n → Fin n → ℤ` is *Euler magic* with constant `γ ≠ 0` when

      M Mᵀ = γ • I,      ∑ k, (M k k)^2 = γ,      ∑ k, (M k (rev k))^2 = γ,

  and *proper* when the `n^2` absolute values `|M i j|` are pairwise distinct.

This file proves structural necessary conditions for the **order 6** case, which
is the smallest order whose status is not settled in the source paper (orders
1, 4, 5, 8 are known to admit proper Euler magic matrices; orders 2 and 3 are
known not to).

Main results.

* `EulerMagic6.gamma_ne_three_mod_four` : no `6 × 6` integer matrix satisfies
  `M Mᵀ = γ I` with `γ ≡ 3 (mod 4)`.
* `EulerMagic6.oddCount_row` / `oddCount_col` : every row and every column of
  such a matrix has exactly `γ mod 4` odd entries, modulo 4.
* `EulerMagic6.proper_gamma_ge_2485` : a proper `6 × 6` matrix with
  `M Mᵀ = γ I` has `γ ≥ 2485`.
-/
import Mathlib

namespace EulerMagic6

open Finset Matrix

/-! ## Object model -/

/-- Rows of `M` are pairwise orthogonal with common squared norm `γ`
(equivalently `M Mᵀ = γ • I`). -/
def RowOrth (n : ℕ) (M : Fin n → Fin n → ℤ) (γ : ℤ) : Prop :=
  ∀ i j, ∑ k, M i k * M j k = if i = j then γ else 0

/-- Columns of `M` are pairwise orthogonal with common squared norm `γ`
(equivalently `Mᵀ M = γ • I`). -/
def ColOrth (n : ℕ) (M : Fin n → Fin n → ℤ) (γ : ℤ) : Prop :=
  ∀ i j, ∑ k, M k i * M k j = if i = j then γ else 0

/-- `M` is Euler magic with constant `γ`: it is `γ`-orthogonal and both main
diagonals also have squared norm `γ`. -/
def IsEulerMagic (n : ℕ) (M : Fin n → Fin n → ℤ) (γ : ℤ) : Prop :=
  γ ≠ 0 ∧ RowOrth n M γ ∧
    (∑ k, (M k k) ^ 2) = γ ∧ (∑ k, (M k k.rev) ^ 2) = γ

/-- `M` is proper: its `n^2` entries have pairwise distinct absolute values. -/
def IsProper (n : ℕ) (M : Fin n → Fin n → ℤ) : Prop :=
  Function.Injective fun p : Fin n × Fin n => (M p.1 p.2).natAbs

/-! ## Column orthogonality follows from row orthogonality -/

theorem colOrth_of_rowOrth {n : ℕ} {M : Fin n → Fin n → ℤ} {γ : ℤ}
    (hγ : γ ≠ 0) (h : RowOrth n M γ) : ColOrth n M γ := by
  classical
  set B : Matrix (Fin n) (Fin n) ℚ := Matrix.of (fun i j => (M i j : ℚ)) with hB
  have hγQ : (γ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hγ
  have h1 : B * Bᵀ = (γ : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
    ext i j
    have hij := h i j
    have hc : ((∑ k, M i k * M j k : ℤ) : ℚ) = ((if i = j then γ else 0 : ℤ) : ℚ) := by
      exact_mod_cast congrArg (fun z : ℤ => (z : ℚ)) hij
    push_cast at hc
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hB, Matrix.of_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [hc]
    split <;> simp
  have h2 : B * ((γ : ℚ)⁻¹ • Bᵀ) = 1 := by
    rw [Matrix.mul_smul, h1, smul_smul, inv_mul_cancel₀ hγQ, one_smul]
  have h3 := mul_eq_one_comm.mp h2
  have h4 : Bᵀ * B = (γ : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
    have h5 := congrArg (fun X : Matrix (Fin n) (Fin n) ℚ => (γ : ℚ) • X) h3
    simp only [Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hγQ, one_smul] at h5
    exact h5
  intro i j
  have h5 := congrFun (congrFun h4 i) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hB, Matrix.of_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h5
  have hfin : ((∑ k, M k i * M k j : ℤ) : ℚ) = ((if i = j then γ else 0 : ℤ) : ℚ) := by
    push_cast
    rw [h5]
    split <;> simp
  exact_mod_cast hfin

/-! ## Rearrangement by row and column permutations

Row and column permutations preserve `M Mᵗ = γ I` but move the two main
diagonals.  Writing `M' i j = M (σ i) (τ j)`, the diagonal cells of `M'` are the
graph of `ρ₁ = τσ⁻¹` and the anti-diagonal cells the graph of `ρ₂ = τ·rev·σ⁻¹`,
so the two diagonal conditions depend on `(σ, τ)` only through the pair
`(ρ₁, ρ₂)`, whose quotient `ρ₁⁻¹ρ₂ = σ·rev·σ⁻¹` is forced to be a conjugate of
`rev`.  This is the even-order substitute for the odd-order mirror-pair
mechanism, and it is what the order-6 search uses: it replaces the `(n!)²`
rearrangements of a candidate by a scan over the `n!` permutations `ρ` with
`∑ k, (M k (ρ k))^2 = γ`. -/

/-- Rearranging rows and columns by permutations preserves `γ`-orthogonality. -/
theorem rowOrth_rearrange {n : ℕ} {M : Fin n → Fin n → ℤ} {γ : ℤ}
    (h : RowOrth n M γ) (σ τ : Equiv.Perm (Fin n)) :
    RowOrth n (fun i j => M (σ i) (τ j)) γ := by
  intro i j
  show ∑ k, M (σ i) (τ k) * M (σ j) (τ k) = _
  rw [Equiv.sum_comp τ (fun k => M (σ i) k * M (σ j) k), h (σ i) (σ j)]
  simp [σ.apply_eq_iff_eq]

/-- The diagonal of a rearrangement runs along the graph of `τσ⁻¹`. -/
theorem sum_sq_diag_rearrange {n : ℕ} (M : Fin n → Fin n → ℤ)
    (σ τ : Equiv.Perm (Fin n)) :
    ∑ k, (M (σ k) (τ k)) ^ 2 = ∑ k, (M k ((τ * σ⁻¹) k)) ^ 2 :=
  Fintype.sum_equiv σ _ _ (fun k => by simp [Equiv.Perm.mul_apply])

/-- The anti-diagonal of a rearrangement runs along the graph of `τ·rev·σ⁻¹`. -/
theorem sum_sq_antidiag_rearrange {n : ℕ} (M : Fin n → Fin n → ℤ)
    (σ τ : Equiv.Perm (Fin n)) :
    ∑ k, (M (σ k) (τ k.rev)) ^ 2
      = ∑ k, (M k ((τ * (Fin.revPerm : Equiv.Perm (Fin n)) * σ⁻¹) k)) ^ 2 :=
  Fintype.sum_equiv σ _ _ (fun k => by simp [Equiv.Perm.mul_apply, Fin.revPerm])

/-- A rearrangement of a `γ`-orthogonal matrix is Euler magic exactly when the
two induced permutations are *good*, i.e. carry squared-entry sum `γ`. -/
theorem isEulerMagic_rearrange_iff {n : ℕ} {M : Fin n → Fin n → ℤ} {γ : ℤ}
    (hγ : γ ≠ 0) (h : RowOrth n M γ) (σ τ : Equiv.Perm (Fin n)) :
    IsEulerMagic n (fun i j => M (σ i) (τ j)) γ ↔
      (∑ k, (M k ((τ * σ⁻¹) k)) ^ 2 = γ ∧
        ∑ k, (M k ((τ * (Fin.revPerm : Equiv.Perm (Fin n)) * σ⁻¹) k)) ^ 2 = γ) := by
  unfold IsEulerMagic
  rw [← sum_sq_diag_rearrange M σ τ, ← sum_sq_antidiag_rearrange M σ τ]
  exact ⟨fun H => ⟨H.2.2.1, H.2.2.2⟩,
    fun H => ⟨hγ, rowOrth_rearrange h σ τ, H.1, H.2⟩⟩

/-- Conversely, any two good permutations whose quotient is a conjugate of `rev`
produce an Euler magic rearrangement, explicitly `τ = ρ₁σ`.  This is the
construction step of the order-6 search. -/
theorem isEulerMagic_of_good_pair {n : ℕ} {M : Fin n → Fin n → ℤ} {γ : ℤ}
    (hγ : γ ≠ 0) (h : RowOrth n M γ) (σ ρ₁ ρ₂ : Equiv.Perm (Fin n))
    (hq : ρ₁⁻¹ * ρ₂ = σ * (Fin.revPerm : Equiv.Perm (Fin n)) * σ⁻¹)
    (h1 : ∑ k, (M k (ρ₁ k)) ^ 2 = γ) (h2 : ∑ k, (M k (ρ₂ k)) ^ 2 = γ) :
    IsEulerMagic n (fun i j => M (σ i) ((ρ₁ * σ) j)) γ := by
  refine (isEulerMagic_rearrange_iff hγ h σ (ρ₁ * σ)).mpr ⟨?_, ?_⟩
  · have e1 : ρ₁ * σ * σ⁻¹ = ρ₁ := by group
    rw [e1]; exact h1
  · have e2 : ρ₁ * σ * (Fin.revPerm : Equiv.Perm (Fin n)) * σ⁻¹ = ρ₂ := by
      have e : ρ₁ * σ * (Fin.revPerm : Equiv.Perm (Fin n)) * σ⁻¹
          = ρ₁ * (σ * (Fin.revPerm : Equiv.Perm (Fin n)) * σ⁻¹) := by group
      rw [e, ← hq]; group
    rw [e2]; exact h2

/-! ## The determinant identity and the odd-order square constraint

These are the first step of Müller's reduction (Acta Arith. **222** (2026),
71–82, §2; recalled by Kominers, arXiv:2607.19416v1, §2), reproved here for the
record because they delimit which orders and which constants can occur.  In
particular `γ` is a perfect square in every odd order, which is why the order-7
search only ever produces square constants. -/

/-- If `a ^ 2 = g ^ (2m+1)` in `ℕ` then `g` is a perfect square. -/
theorem nat_sq_of_odd_pow {g a m : ℕ} (h : a ^ 2 = g ^ (2 * m + 1)) :
    ∃ t, g = t ^ 2 := by
  rcases Nat.eq_zero_or_pos g with hg | hg
  · exact ⟨0, by simp [hg]⟩
  · have hdvd : (g ^ m) ^ 2 ∣ a ^ 2 := by
      rw [h, ← pow_mul]; exact ⟨g, by ring⟩
    obtain ⟨t, ht⟩ := (Nat.pow_dvd_pow_iff two_ne_zero).mp hdvd
    refine ⟨t, ?_⟩
    have hpos : 0 < (g ^ m) ^ 2 := pow_pos (pow_pos hg m) 2
    have key : (g ^ m) ^ 2 * t ^ 2 = (g ^ m) ^ 2 * g := by
      rw [← mul_pow, ← ht, h, ← pow_mul]; ring
    exact (Nat.eq_of_mul_eq_mul_left hpos key).symm

/-- The orthogonality constant of a nonempty `γ`-orthogonal matrix is a sum of
squares, hence nonnegative. -/
theorem gamma_nonneg {n : ℕ} (hn : n ≠ 0) {M : Fin n → Fin n → ℤ} {γ : ℤ}
    (h : RowOrth n M γ) : 0 ≤ γ := by
  have hi : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  have h0 : ∑ k, M hi k * M hi k = γ := by simpa using h hi hi
  rw [← h0]
  exact Finset.sum_nonneg fun k _ => mul_self_nonneg _

/-- `det(M)^2 = γ^n` for a `γ`-orthogonal matrix of order `n`. -/
theorem det_sq_eq_gamma_pow {n : ℕ} {M : Fin n → Fin n → ℤ} {γ : ℤ}
    (h : RowOrth n M γ) : ((Matrix.of M).det) ^ 2 = γ ^ n := by
  have h1 : (Matrix.of M) * (Matrix.of M)ᵀ = γ • (1 : Matrix (Fin n) (Fin n) ℤ) := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    rw [h i j]
    split <;> simp
  have h2 := congrArg Matrix.det h1
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_one] at h2
  simpa [sq, Fintype.card_fin] using h2

/-- In odd order the orthogonality constant is a perfect square. -/
theorem gamma_isSquare_of_odd {n : ℕ} (hn : n % 2 = 1) {M : Fin n → Fin n → ℤ}
    {γ : ℤ} (h : RowOrth n M γ) : ∃ c : ℤ, γ = c ^ 2 := by
  have hγ : 0 ≤ γ := gamma_nonneg (by omega) h
  have hnat : ((Matrix.of M).det.natAbs) ^ 2 = (γ.natAbs) ^ (2 * (n / 2) + 1) := by
    have hn' : 2 * (n / 2) + 1 = n := by omega
    rw [hn', ← Int.natAbs_pow, ← Int.natAbs_pow, det_sq_eq_gamma_pow h]
  obtain ⟨t, ht⟩ := nat_sq_of_odd_pow hnat
  refine ⟨(t : ℤ), ?_⟩
  have hc : ((γ.natAbs : ℕ) : ℤ) = ((t ^ 2 : ℕ) : ℤ) := by
    exact_mod_cast congrArg (fun x : ℕ => (x : ℤ)) ht
  rw [Int.natAbs_of_nonneg hγ] at hc
  simpa using hc

/-! ## Parity structure -/

/-- Parity indicator of an entry: `1` if the entry is odd, `0` if it is even. -/
def par {n : ℕ} (M : Fin n → Fin n → ℤ) (i j : Fin n) : ℕ :=
  if (2 : ℤ) ∣ M i j then 0 else 1

theorem par_le_one {n : ℕ} (M : Fin n → Fin n → ℤ) (i j : Fin n) : par M i j ≤ 1 := by
  unfold par; split <;> norm_num

theorem sq_mod_four (x : ℤ) : x ^ 2 % 4 = (if (2 : ℤ) ∣ x then 0 else 1) := by
  rcases Int.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hd : (2 : ℤ) ∣ (k + k) := ⟨k, by ring⟩
    rw [if_pos hd]
    have : (k + k) ^ 2 = 4 * k ^ 2 := by ring
    omega
  · have hd : ¬ ((2 : ℤ) ∣ (2 * k + 1)) := by omega
    rw [if_neg hd]
    have : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
    omega

theorem mul_mod_two (x y : ℤ) :
    (x * y) % 2 =
      ((if (2 : ℤ) ∣ x then 0 else 1) * (if (2 : ℤ) ∣ y then 0 else 1) : ℤ) % 2 := by
  rcases Int.even_or_odd x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases Int.even_or_odd y with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · rw [if_pos ⟨a, by ring⟩, if_pos ⟨b, by ring⟩]
    have : (a + a) * (b + b) = 2 * (2 * (a * b)) := by ring
    omega
  · rw [if_pos ⟨a, by ring⟩, if_neg (by omega)]
    have : (a + a) * (2 * b + 1) = 2 * (a * (2 * b + 1)) := by ring
    omega
  · rw [if_neg (by omega), if_pos ⟨b, by ring⟩]
    have : (2 * a + 1) * (b + b) = 2 * ((2 * a + 1) * b) := by ring
    omega
  · rw [if_neg (by omega), if_neg (by omega)]
    have : (2 * a + 1) * (2 * b + 1) = 2 * (2 * a * b + a + b) + 1 := by ring
    omega

/-- Each row of a `γ`-orthogonal integer matrix has, modulo 4, exactly `γ` odd
entries. -/
theorem oddCount_row {n : ℕ} {M : Fin n → Fin n → ℤ} {γ : ℤ}
    (h : RowOrth n M γ) (i : Fin n) :
    ((∑ k, par M i k : ℕ) : ℤ) % 4 = γ % 4 := by
  have hii := h i i
  rw [if_pos rfl] at hii
  have hstep : γ % 4 = (∑ k, ((par M i k : ℕ) : ℤ)) % 4 := by
    rw [← hii, Finset.sum_int_mod]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have := sq_mod_four (M i k)
    rw [show M i k * M i k = (M i k) ^ 2 by ring, this]
    unfold par
    split <;> simp
  rw [hstep]
  push_cast
  rfl

/-- Each column of a `γ`-orthogonal integer matrix has, modulo 4, exactly `γ`
odd entries. -/
theorem oddCount_col {n : ℕ} {M : Fin n → Fin n → ℤ} {γ : ℤ}
    (h : ColOrth n M γ) (j : Fin n) :
    ((∑ k, par M k j : ℕ) : ℤ) % 4 = γ % 4 := by
  have hjj := h j j
  rw [if_pos rfl] at hjj
  have hstep : γ % 4 = (∑ k, ((par M k j : ℕ) : ℤ)) % 4 := by
    rw [← hjj, Finset.sum_int_mod]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have := sq_mod_four (M k j)
    rw [show M k j * M k j = (M k j) ^ 2 by ring, this]
    unfold par
    split <;> simp
  rw [hstep]
  push_cast
  rfl

/-- Two distinct rows overlap in an even number of odd positions. -/
theorem overlap_even {n : ℕ} {M : Fin n → Fin n → ℤ} {γ : ℤ}
    (h : RowOrth n M γ) {i j : Fin n} (hij : i ≠ j) :
    (∑ k, par M i k * par M j k) % 2 = 0 := by
  have hz := h i j
  rw [if_neg hij] at hz
  have hterm : ∀ k : Fin n,
      ((par M i k : ℤ) * (par M j k : ℤ)) % 2 = (M i k * M j k) % 2 := by
    intro k
    rw [mul_mod_two (M i k) (M j k)]
    unfold par
    split <;> split <;> simp
  have key : (∑ k : Fin n, ((par M i k : ℤ) * (par M j k : ℤ))) % 2 = 0 := by
    rw [Finset.sum_int_mod, Finset.sum_congr rfl (fun k _ => hterm k),
      ← Finset.sum_int_mod, hz]
    simp
  have hcast : ((∑ k : Fin n, (par M i k * par M j k) : ℕ) : ℤ) % 2 = 0 := by
    push_cast
    exact key
  omega

/-! ## The order-6 obstruction: `γ ≢ 3 (mod 4)` -/

/-- Purely combinatorial core: there is no `6 × 6` matrix of `0/1` entries all of
whose rows and columns have exactly three ones and whose distinct rows overlap
in an even number of positions. -/
theorem no_weight_three_selforthogonal (e : Fin 6 → Fin 6 → ℕ)
    (h01 : ∀ i k, e i k ≤ 1)
    (hrow : ∀ i, ∑ k, e i k = 3)
    (hcol : ∀ k, ∑ i, e i k = 3)
    (hov : ∀ i j, i ≠ j → (∑ k, e i k * e j k) % 2 = 0) : False := by
  have hex : ∀ i j : Fin 6, ∃ m : Fin 6, m ≠ i ∧ m ≠ j := by decide
  have hle : ∀ i j, (∑ k, e i k * e j k) ≤ 3 := by
    intro i j
    calc (∑ k, e i k * e j k) ≤ ∑ k, e i k := by
          refine Finset.sum_le_sum fun k _ => ?_
          simpa using Nat.mul_le_mul_left (e i k) (h01 j k)
      _ = 3 := hrow i
  have hdiag : ∀ i, (∑ k, e i k * e i k) = 3 := by
    intro i
    rw [← hrow i]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (h01 i k) with h | h <;> simp [h]
  have hne : ∀ i j, i ≠ j → (∑ k, e i k * e j k) ≠ 0 := by
    intro i j hij h0
    have hz : ∀ k, e i k * e j k = 0 := fun k => Finset.sum_eq_zero_iff.1 h0 k (mem_univ k)
    have hb : ∀ k, e i k + e j k ≤ 1 := by
      intro k
      rcases Nat.eq_zero_or_pos (e i k) with hk | hk
      · simp [hk, h01 j k]
      · have hj0 : e j k = 0 := by
          rcases Nat.eq_zero_or_pos (e j k) with h' | h'
          · exact h'
          · exact absurd (hz k) (Nat.mul_ne_zero (by omega) (by omega))
        simp [hj0, h01 i k]
    have h6 : ∑ k, (e i k + e j k) = 6 := by
      rw [Finset.sum_add_distrib, hrow i, hrow j]
    have hsum : ∀ k, e i k + e j k = 1 := by
      intro k
      by_contra hk
      have hk0 : e i k + e j k = 0 := by have := hb k; omega
      have hlt : ∑ x, (e i x + e j x) < ∑ _x : Fin 6, 1 :=
        Finset.sum_lt_sum (fun x _ => hb x) ⟨k, mem_univ k, by omega⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one] at hlt
      omega
    obtain ⟨m, hmi, hmj⟩ := hex i j
    have key : (∑ k, e m k * e i k) + (∑ k, e m k * e j k) = 3 := by
      rw [← Finset.sum_add_distrib, ← hrow m]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Nat.mul_add, hsum k, Nat.mul_one]
    have e1 := hov m i hmi
    have e2 := hov m j hmj
    omega
  have hexact : ∀ i j, i ≠ j → (∑ k, e i k * e j k) = 2 := by
    intro i j hij
    have := hov i j hij
    have := hle i j
    have := hne i j hij
    omega
  have hL : ∑ i, ∑ j, ∑ k, e i k * e j k = 78 := by
    have hcnt : ∀ i : Fin 6, (∑ j : Fin 6, if i = j then (3 : ℕ) else 2) = 13 := by decide
    have step : ∀ i : Fin 6, ∑ j, ∑ k, e i k * e j k = 13 := by
      intro i
      have h2 : ∀ j : Fin 6, (∑ k, e i k * e j k) = if i = j then 3 else 2 := by
        intro j
        by_cases hij : i = j
        · subst hij; simp [hdiag i]
        · simp [hij, hexact i j hij]
      rw [Finset.sum_congr rfl fun j _ => h2 j, hcnt i]
    rw [Finset.sum_congr rfl fun i _ => step i]
    decide
  have hR : ∑ i, ∑ j, ∑ k, e i k * e j k = 54 := by
    have step : ∀ i : Fin 6, ∑ j, ∑ k, e i k * e j k = 9 := by
      intro i
      rw [Finset.sum_comm]
      have h2 : ∀ k : Fin 6, ∑ j, e i k * e j k = e i k * 3 := by
        intro k; rw [← Finset.mul_sum, hcol k]
      rw [Finset.sum_congr rfl fun k _ => h2 k, ← Finset.sum_mul, hrow i]
      norm_num
    rw [Finset.sum_congr rfl fun i _ => step i]
    decide
  omega


/-- **No `6 × 6` integer matrix satisfies `M Mᵀ = γ I` with `γ ≡ 3 (mod 4)`.**

(This is an elementary special case of the classical rational-equivalence
condition for the quadratic forms `⟨1,…,1⟩` and `⟨γ,…,γ⟩` in dimension
`n ≡ 2 (mod 4)`.) -/
theorem gamma_ne_three_mod_four {M : Fin 6 → Fin 6 → ℤ} {γ : ℤ}
    (hγ : γ ≠ 0) (h : RowOrth 6 M γ) : γ % 4 ≠ 3 := by
  intro hmod
  have hc := colOrth_of_rowOrth hγ h
  refine no_weight_three_selforthogonal (par M) (par_le_one M) ?_ ?_ ?_
  · intro i
    have h1 := oddCount_row h i
    have h2 : ∑ k, par M i k ≤ 6 := by
      calc ∑ k, par M i k ≤ ∑ _k : Fin 6, 1 :=
            Finset.sum_le_sum fun k _ => par_le_one M i k
        _ = 6 := by simp
    rw [hmod] at h1
    omega
  · intro k
    have h1 := oddCount_col hc k
    have h2 : ∑ i, par M i k ≤ 6 := by
      calc ∑ i, par M i k ≤ ∑ _i : Fin 6, 1 :=
            Finset.sum_le_sum fun i _ => par_le_one M i k
        _ = 6 := by simp
    rw [hmod] at h1
    omega
  · intro i j hij
    exact overlap_even h hij

/-! ## The counting bound for proper matrices -/

/-- For a monotone `f : ℕ → ℕ` and a finite set `T ⊆ ℕ`, the sum of `f` over `T`
is at least the sum of `f` over `{0, …, |T| - 1}`. -/
theorem sum_range_card_le_sum {f : ℕ → ℕ} (hf : Monotone f) (T : Finset ℕ) :
    ∑ k ∈ range T.card, f k ≤ ∑ x ∈ T, f x := by
  induction T using Finset.strongInduction with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl | hT
    · simp
    · set m := T.max' hT with hmdef
      have hm : m ∈ T := T.max'_mem hT
      have hmax : ∀ x ∈ T, x ≤ m := fun x hx => T.le_max' x hx
      have hcard : T.card ≤ m + 1 := by
        have hsub : T ⊆ range (m + 1) := fun x hx => mem_range.2 (Nat.lt_succ_of_le (hmax x hx))
        simpa using Finset.card_le_card hsub
      have hpos : 1 ≤ T.card := Finset.card_pos.2 hT
      have herase : (T.erase m).card = T.card - 1 := Finset.card_erase_of_mem hm
      have hih := ih (T.erase m) (Finset.erase_ssubset hm)
      rw [herase] at hih
      have hsplit : ∑ k ∈ range T.card, f k = (∑ k ∈ range (T.card - 1), f k) + f (T.card - 1) := by
        conv_lhs => rw [show T.card = (T.card - 1) + 1 by omega]
        rw [Finset.sum_range_succ]
      have hTsplit : ∑ x ∈ T, f x = f m + ∑ x ∈ T.erase m, f x :=
        (Finset.add_sum_erase _ _ hm).symm
      have hfm : f (T.card - 1) ≤ f m := hf (by omega)
      omega

theorem sum_sq_entries {n : ℕ} {M : Fin n → Fin n → ℤ} {γ : ℤ}
    (h : RowOrth n M γ) : ∑ i, ∑ j, (M i j) ^ 2 = n * γ := by
  have hrow : ∀ i, ∑ j, (M i j) ^ 2 = γ := by
    intro i
    have hii := h i i
    rw [if_pos rfl] at hii
    rw [← hii]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_congr rfl fun i _ => hrow i]
  simp [mul_comm]

/-- **A proper `6 × 6` integer matrix with `M Mᵀ = γ I` has `γ ≥ 2485`.**

In particular this bound holds for a proper Euler magic matrix of order 6. -/
theorem proper_gamma_ge_2485 {M : Fin 6 → Fin 6 → ℤ} {γ : ℤ}
    (h : RowOrth 6 M γ) (hp : IsProper 6 M) : 2485 ≤ γ := by
  classical
  set v : Fin 6 × Fin 6 → ℕ := fun p => (M p.1 p.2).natAbs with hv
  set T : Finset ℕ := Finset.image v Finset.univ with hT
  have hcard : T.card = 36 := by
    rw [hT, Finset.card_image_of_injective _ hp]
    simp
  have hmono : Monotone (fun k : ℕ => k ^ 2) := fun a b hab => Nat.pow_le_pow_left hab 2
  have hlow := sum_range_card_le_sum hmono T
  rw [hcard] at hlow
  have hrange : ∑ k ∈ range 36, k ^ 2 = 14910 := by decide
  have himg : ∑ x ∈ T, x ^ 2 = ∑ p : Fin 6 × Fin 6, (v p) ^ 2 := by
    rw [hT, Finset.sum_image (fun a _ b _ hab => hp hab)]
  have hsum : ((∑ p : Fin 6 × Fin 6, (v p) ^ 2 : ℕ) : ℤ) = 6 * γ := by
    have hse := sum_sq_entries h
    norm_num at hse
    rw [← hse, Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have : ((v (a, b) : ℕ) : ℤ) = |M a b| := by
      rw [hv]; exact (Int.abs_eq_natAbs (M a b)).symm
    rw [this, sq_abs]
  rw [hrange, himg] at hlow
  have : (14910 : ℤ) ≤ 6 * γ := by
    rw [← hsum]
    exact_mod_cast hlow
  omega


/-! ## Refinement for odd `γ`

For odd `γ` the parity pattern of a `6 × 6` `γ`-orthogonal matrix is very
rigid: every row has either exactly one or exactly five odd entries, and the
two cases cannot be mixed.  This forces the number of odd entries to be `6` or
`30`, which in turn pushes the counting bound for proper matrices from `2485`
up to `5751`. -/

theorem exists_rep_one {f : Fin 6 → ℕ} (h01 : ∀ k, f k ≤ 1) (h : ∑ k, f k = 1) :
    ∃ p, ∀ k, f k = if k = p then 1 else 0 := by
  have hex : ∃ p, f p ≠ 0 := by
    by_contra hc
    push_neg at hc
    rw [Finset.sum_congr rfl (fun k _ => hc k)] at h
    simp at h
  obtain ⟨p, hp⟩ := hex
  have hp1 : f p = 1 := by have := h01 p; omega
  refine ⟨p, fun k => ?_⟩
  by_cases hk : k = p
  · simp [hk, hp1]
  · simp only [hk, if_false]
    have hsplit : f p + ∑ x ∈ univ.erase p, f x = 1 := by
      rw [Finset.add_sum_erase _ _ (mem_univ p)]; exact h
    have hz : ∑ x ∈ univ.erase p, f x = 0 := by omega
    exact Finset.sum_eq_zero_iff.1 hz k (Finset.mem_erase.2 ⟨hk, mem_univ k⟩)

theorem exists_rep_five {f : Fin 6 → ℕ} (h01 : ∀ k, f k ≤ 1) (h : ∑ k, f k = 5) :
    ∃ q, ∀ k, f k = if k = q then 0 else 1 := by
  have hg01 : ∀ k, 1 - f k ≤ 1 := fun k => by omega
  have hgs : ∑ k, (1 - f k) = 1 := by
    have hsum : ∑ k, ((1 - f k) + f k) = ∑ _k : Fin 6, 1 :=
      Finset.sum_congr rfl fun k _ => by have := h01 k; omega
    rw [Finset.sum_add_distrib, h] at hsum
    simp at hsum
    omega
  obtain ⟨q, hq⟩ := exists_rep_one hg01 hgs
  refine ⟨q, fun k => ?_⟩
  have hk := hq k
  have hb := h01 k
  by_cases hkq : k = q <;> simp [hkq] at hk ⊢ <;> omega

theorem overlap_11 (p1 p2 : Fin 6) :
    (∑ k, (if k = p1 then 1 else 0) * (if k = p2 then (1 : ℕ) else 0))
      = if p1 = p2 then 1 else 0 := by
  fin_cases p1 <;> fin_cases p2 <;> decide

theorem overlap_15 (p q : Fin 6) :
    (∑ k, (if k = p then 1 else 0) * (if k = q then (0 : ℕ) else 1))
      = if p = q then 0 else 1 := by
  fin_cases p <;> fin_cases q <;> decide

theorem overlap_55 (q1 q2 : Fin 6) :
    (∑ k, (if k = q1 then 0 else 1) * (if k = q2 then (0 : ℕ) else 1))
      = if q1 = q2 then 5 else 4 := by
  fin_cases q1 <;> fin_cases q2 <;> decide

/-- A `0/1` matrix of order 6 whose rows all have weight 1 or 5 and whose
distinct rows overlap evenly cannot mix the two weights. -/
theorem weights_uniform (e : Fin 6 → Fin 6 → ℕ)
    (h01 : ∀ i k, e i k ≤ 1)
    (hw : ∀ i, ∑ k, e i k = 1 ∨ ∑ k, e i k = 5)
    (hov : ∀ i j, i ≠ j → (∑ k, e i k * e j k) % 2 = 0) :
    (∀ i, ∑ k, e i k = 1) ∨ (∀ i, ∑ k, e i k = 5) := by
  have hex : ∀ i j : Fin 6, ∃ m : Fin 6, m ≠ i ∧ m ≠ j := by decide
  by_contra hcon
  push_neg at hcon
  obtain ⟨⟨i0, hi0⟩, ⟨j0, hj0⟩⟩ := hcon
  have h5 : ∑ k, e i0 k = 5 := (hw i0).resolve_left hi0
  have h1 : ∑ k, e j0 k = 1 := (hw j0).resolve_right hj0
  have hij : i0 ≠ j0 := by intro hh; rw [hh, h1] at h5; omega
  obtain ⟨q1, hq1⟩ := exists_rep_five (fun k => h01 i0 k) h5
  obtain ⟨p, hp⟩ := exists_rep_one (fun k => h01 j0 k) h1
  have hpq1 : p = q1 := by
    have hb := hov j0 i0 (Ne.symm hij)
    rw [Finset.sum_congr rfl (fun k _ => by rw [hp k, hq1 k]), overlap_15 p q1] at hb
    by_cases hh : p = q1
    · exact hh
    · simp [hh] at hb
  obtain ⟨m, hmi, hmj⟩ := hex i0 j0
  rcases hw m with hm1 | hm5
  · obtain ⟨p2, hp2⟩ := exists_rep_one (fun k => h01 m k) hm1
    have hne : p ≠ p2 := by
      have hb := hov j0 m (by simpa [eq_comm] using hmj)
      rw [Finset.sum_congr rfl (fun k _ => by rw [hp k, hp2 k]), overlap_11 p p2] at hb
      by_cases hh : p = p2
      · simp [hh] at hb
      · exact hh
    have heq : p2 = q1 := by
      have hb := hov m i0 hmi
      rw [Finset.sum_congr rfl (fun k _ => by rw [hp2 k, hq1 k]), overlap_15 p2 q1] at hb
      by_cases hh : p2 = q1
      · exact hh
      · simp [hh] at hb
    exact hne (by rw [hpq1, heq])
  · obtain ⟨q2, hq2⟩ := exists_rep_five (fun k => h01 m k) hm5
    have hpq2 : p = q2 := by
      have hb := hov j0 m (by simpa [eq_comm] using hmj)
      rw [Finset.sum_congr rfl (fun k _ => by rw [hp k, hq2 k]), overlap_15 p q2] at hb
      by_cases hh : p = q2
      · exact hh
      · simp [hh] at hb
    have hne : q1 ≠ q2 := by
      have hb := hov i0 m (Ne.symm hmi)
      rw [Finset.sum_congr rfl (fun k _ => by rw [hq1 k, hq2 k]), overlap_55 q1 q2] at hb
      by_cases hh : q1 = q2
      · simp [hh] at hb
      · exact hh
    exact hne (by rw [← hpq1, hpq2])

/-- **For odd `γ`, a `6 × 6` integer matrix with `M Mᵀ = γ I` has exactly 6 or
exactly 30 odd entries.** -/
theorem oddTotal_six_or_thirty {M : Fin 6 → Fin 6 → ℤ} {γ : ℤ}
    (hγ : γ ≠ 0) (h : RowOrth 6 M γ) (hodd : γ % 2 = 1) :
    (∑ i, ∑ k, par M i k) = 6 ∨ (∑ i, ∑ k, par M i k) = 30 := by
  have h3 := gamma_ne_three_mod_four hγ h
  have hmod : γ % 4 = 1 := by omega
  have hw : ∀ i, ∑ k, par M i k = 1 ∨ ∑ k, par M i k = 5 := by
    intro i
    have h1 := oddCount_row h i
    have h2 : ∑ k, par M i k ≤ 6 := by
      calc ∑ k, par M i k ≤ ∑ _k : Fin 6, 1 :=
            Finset.sum_le_sum fun k _ => par_le_one M i k
        _ = 6 := by simp
    rw [hmod] at h1
    omega
  rcases weights_uniform (par M) (par_le_one M) hw
      (fun i j hij => overlap_even h hij) with hall | hall
  · left
    rw [Finset.sum_congr rfl fun i _ => hall i]
    decide
  · right
    rw [Finset.sum_congr rfl fun i _ => hall i]
    decide

theorem par_eq_natAbs_mod {n : ℕ} (M : Fin n → Fin n → ℤ) (i j : Fin n) :
    par M i j = (M i j).natAbs % 2 := by
  unfold par
  rcases Int.even_or_odd (M i j) with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [if_pos ⟨k, by rw [hk]; ring⟩, hk]
    omega
  · rw [if_neg (by rw [hk]; omega), hk]
    omega

/-- Sharp lower bound for the sum of squares of a finite set of naturals that
all have the same parity `r`. -/
theorem sum_sq_lower {S : Finset ℕ} {r : ℕ} (hpar : ∀ x ∈ S, x % 2 = r) :
    ∑ k ∈ range S.card, (2 * k + r) ^ 2 ≤ ∑ x ∈ S, x ^ 2 := by
  classical
  have hinj : ∀ a ∈ S, ∀ b ∈ S, a / 2 = b / 2 → a = b := by
    intro a ha b hb hab
    have h1 := hpar a ha
    have h2 := hpar b hb
    omega
  set S' := S.image (fun x => x / 2) with hS'
  have hcard : S'.card = S.card :=
    Finset.card_image_of_injOn (fun a ha b hb hab => hinj a ha b hb hab)
  have hsum : ∑ y ∈ S', (2 * y + r) ^ 2 = ∑ x ∈ S, x ^ 2 := by
    rw [hS', Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun x hx => ?_
    have := hpar x hx
    congr 1
    omega
  rw [← hsum, ← hcard]
  exact sum_range_card_le_sum (fun a b hab => Nat.pow_le_pow_left (by omega) 2) S'

/-- **A proper `6 × 6` integer matrix with `M Mᵀ = γ I` and `γ` odd has
`γ ≥ 5751`.** -/
theorem proper_odd_gamma_ge_5751 {M : Fin 6 → Fin 6 → ℤ} {γ : ℤ}
    (hγ : γ ≠ 0) (h : RowOrth 6 M γ) (hp : IsProper 6 M) (hodd : γ % 2 = 1) :
    5751 ≤ γ := by
  classical
  set v : Fin 6 × Fin 6 → ℕ := fun p => (M p.1 p.2).natAbs with hv
  have hsum : ((∑ p : Fin 6 × Fin 6, (v p) ^ 2 : ℕ) : ℤ) = 6 * γ := by
    have hse := sum_sq_entries h
    norm_num at hse
    rw [← hse, Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hab : ((v (a, b) : ℕ) : ℤ) = |M a b| := by
      rw [hv]; exact (Int.abs_eq_natAbs (M a b)).symm
    rw [hab, sq_abs]
  set F1 : Finset (Fin 6 × Fin 6) := univ.filter (fun p => v p % 2 = 1) with hF1
  set F0 : Finset (Fin 6 × Fin 6) := univ.filter (fun p => ¬ (v p % 2 = 1)) with hF0
  have hcards : F1.card + F0.card = 36 := by
    rw [hF1, hF0, Finset.card_filter_add_card_filter_not]
    simp
  have hc1 : F1.card = ∑ i, ∑ k, par M i k := by
    rw [hF1, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [par_eq_natAbs_mod M a b, hv]
    by_cases hb : (M a b).natAbs % 2 = 1
    · simp [hb]
    · simp [hb]
      omega
  have hsplit : (∑ p ∈ F1, (v p) ^ 2) + (∑ p ∈ F0, (v p) ^ 2)
      = ∑ p : Fin 6 × Fin 6, (v p) ^ 2 := by
    rw [hF1, hF0]
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  -- lower bound the two halves
  have hinjOn : ∀ (F : Finset (Fin 6 × Fin 6)), ∀ a ∈ F, ∀ b ∈ F, v a = v b → a = b :=
    fun F a _ b _ hab => hp hab
  have hO : ∑ x ∈ F1.image v, x ^ 2 = ∑ p ∈ F1, (v p) ^ 2 :=
    Finset.sum_image (hinjOn F1)
  have hE : ∑ x ∈ F0.image v, x ^ 2 = ∑ p ∈ F0, (v p) ^ 2 :=
    Finset.sum_image (hinjOn F0)
  have hOcard : (F1.image v).card = F1.card :=
    Finset.card_image_of_injOn (fun a ha b hb hab => hinjOn F1 a ha b hb hab)
  have hEcard : (F0.image v).card = F0.card :=
    Finset.card_image_of_injOn (fun a ha b hb hab => hinjOn F0 a ha b hb hab)
  have hOpar : ∀ x ∈ F1.image v, x % 2 = 1 := by
    intro x hx
    obtain ⟨p, hpF, rfl⟩ := Finset.mem_image.1 hx
    rw [hF1] at hpF
    exact (Finset.mem_filter.1 hpF).2
  have hEpar : ∀ x ∈ F0.image v, x % 2 = 0 := by
    intro x hx
    obtain ⟨p, hpF, rfl⟩ := Finset.mem_image.1 hx
    rw [hF0] at hpF
    have := (Finset.mem_filter.1 hpF).2
    omega
  have hOlow := sum_sq_lower hOpar
  have hElow := sum_sq_lower hEpar
  rw [hOcard, hO] at hOlow
  rw [hEcard, hE] at hElow
  rcases oddTotal_six_or_thirty hγ h hodd with h6 | h30
  · have hF1c : F1.card = 6 := by rw [hc1, h6]
    have hF0c : F0.card = 30 := by omega
    rw [hF1c] at hOlow
    rw [hF0c] at hElow
    have e1 : ∑ k ∈ range 6, (2 * k + 1) ^ 2 = 286 := by decide
    have e0 : ∑ k ∈ range 30, (2 * k + 0) ^ 2 = 34220 := by decide
    rw [e1] at hOlow
    rw [e0] at hElow
    have hnat : 34506 ≤ ∑ p : Fin 6 × Fin 6, (v p) ^ 2 := by
      rw [← hsplit]; omega
    have hz : (34506 : ℤ) ≤ 6 * γ := by
      rw [← hsum]; exact_mod_cast hnat
    omega
  · have hF1c : F1.card = 30 := by rw [hc1, h30]
    have hF0c : F0.card = 6 := by omega
    rw [hF1c] at hOlow
    rw [hF0c] at hElow
    have e1 : ∑ k ∈ range 30, (2 * k + 1) ^ 2 = 35990 := by decide
    have e0 : ∑ k ∈ range 6, (2 * k + 0) ^ 2 = 220 := by decide
    rw [e1] at hOlow
    rw [e0] at hElow
    have hnat : 36210 ≤ ∑ p : Fin 6 × Fin 6, (v p) ^ 2 := by
      rw [← hsplit]; omega
    have hz : (36210 : ℤ) ≤ 6 * γ := by
      rw [← hsum]; exact_mod_cast hnat
    omega

/-! ## Controls

The definitions above are validated against the neighbouring order 4, where a
proper Euler magic matrix is classically known to exist.  The witness below was
produced by the same generation pipeline that is used for the order-6 search,
and is verified here by kernel computation. -/

/-- A proper Euler magic matrix of order 4 with `γ = 12750`. -/
def M4 : Fin 4 → Fin 4 → ℤ :=
  ![![-13, -42, -104, -1],
    ![44, -79, 27, -62],
    ![-57, -68, 34, 61],
    ![86, -11, -7, 72]]

theorem M4_rowOrth : RowOrth 4 M4 12750 := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

theorem M4_isEulerMagic : IsEulerMagic 4 M4 12750 :=
  ⟨by norm_num, M4_rowOrth, by decide, by decide⟩

theorem M4_isProper : IsProper 4 M4 := by
  intro a b h
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;> simp_all [M4]

/-- Injected-fault control: perturbing a single entry of `M4` destroys row
orthogonality, so the verification is not vacuous. -/
def M4fault : Fin 4 → Fin 4 → ℤ :=
  ![![-13, -42, -104, -1],
    ![44, -79, 27, -62],
    ![-57, -68, 34, 61],
    ![86, -11, -7, 73]]

theorem M4fault_not_rowOrth : ¬ RowOrth 4 M4fault 12750 := by
  intro h
  have := h 3 3
  revert this
  decide

/-- Injected-fault control: duplicating an absolute value destroys properness. -/
def M4dup : Fin 4 → Fin 4 → ℤ :=
  ![![-11, -42, -104, -1],
    ![44, -79, 27, -62],
    ![-57, -68, 34, 61],
    ![86, -11, -7, 72]]

theorem M4dup_not_proper : ¬ IsProper 4 M4dup := by
  intro h
  have : ((0 : Fin 4), (0 : Fin 4)) = ((3 : Fin 4), (1 : Fin 4)) := h (by decide)
  exact absurd this (by decide)

/-! ## The order-6 witness -/

/-- A proper Euler magic matrix of order 6 with `γ = 43290`. -/
def M6 : Fin 6 → Fin 6 → ℤ :=
  ![![-68, -58, 23, -175, -52, -38],
    ![-75, 150, 36, 6, 12, -117],
    ![93, 100, 18, -108, 82, 77],
    ![-10, -84, 79, 7, 162, -60],
    ![24, -9, -180, -30, 57, -78],
    ![154, -17, 50, -4, -65, -112]]

theorem M6_rowOrth : RowOrth 6 M6 43290 := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

theorem M6_isEulerMagic : IsEulerMagic 6 M6 43290 :=
  ⟨by norm_num, M6_rowOrth, by decide, by decide⟩

theorem M6_isProper : IsProper 6 M6 := by
  unfold IsProper
  decide

/-- A second, independent proper Euler magic matrix of order 6, with the
smaller constant `γ = 18500`.  (It is the primitive form of the second witness
found by the search; the raw witness is `4 • M6b`, with `γ = 296000`.) -/
def M6b : Fin 6 → Fin 6 → ℤ :=
  ![![-55, -52, -89, -53, -21, 40],
    ![-30, -83, 49, -2, 91, 5],
    ![69, -71, -42, 81, -18, 7],
    ![90, 9, -37, -74, 57, -15],
    ![-33, -8, -41, 13, 11, -124],
    ![25, -61, 58, -59, -78, -35]]

theorem M6b_rowOrth : RowOrth 6 M6b 18500 := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

theorem M6b_isEulerMagic : IsEulerMagic 6 M6b 18500 :=
  ⟨by norm_num, M6b_rowOrth, by decide, by decide⟩

theorem M6b_isProper : IsProper 6 M6b := by
  unfold IsProper
  decide

/-- **Main result of production run 001.**  A proper Euler magic matrix of
order 6 exists. -/
theorem exists_proper_eulerMagic_six :
    ∃ (M : Fin 6 → Fin 6 → ℤ) (γ : ℤ), IsEulerMagic 6 M γ ∧ IsProper 6 M :=
  ⟨M6, 43290, M6_isEulerMagic, M6_isProper⟩

/-- The entrywise squares of `M6` form a `6 × 6` magic square whose `36` cells
are pairwise distinct squares: every row, every column and both main diagonals
sum to `γ = 43290`. -/
theorem M6_magicSquareOfSquares :
    (∀ i, ∑ j, (M6 i j) ^ 2 = 43290) ∧ (∀ j, ∑ i, (M6 i j) ^ 2 = 43290) ∧
      (∑ k, (M6 k k) ^ 2 = 43290) ∧ (∑ k, (M6 k k.rev) ^ 2 = 43290) ∧
      IsProper 6 M6 := by
  refine ⟨fun i => ?_, fun j => ?_, by decide, by decide, M6_isProper⟩
  · have := M6_rowOrth i i
    simpa [sq, mul_comm] using this
  · have := colOrth_of_rowOrth (by norm_num) M6_rowOrth j j
    simpa [sq, mul_comm] using this

/-! ## Known-value control: the published order-5 matrix

The order-5 matrix of Kominers, *A proper Euler magic matrix of order 5*
(arXiv:2607.19416v1), Theorem 4.1, is re-verified here against the same
definitions used for the order-6 witness.  It is a published example, so this
is a control on the object model, not a result. -/

/-- The order-5 matrix of arXiv:2607.19416v1, Theorem 4.1. -/
def M5 : Fin 5 → Fin 5 → ℤ :=
  ![![-19542686397802, -13439137777515, -1474919728136, 6737359718344,
      -9218248300850],
    ![-10456746813053, 5294014476286, 9695843480720, 9071853210066,
      19529272313780],
    ![4424759184408, -16419868506296, -13458642519241, -2684411900500,
      14749197281360],
    ![-4204607349428, 13420420317418, -20103594654072, 9642581583638,
      -387581848675],
    ![12905547621190, -6059186828480, 3687299320340, 21614683395155,
      -3318569388306]]

theorem M5_rowOrth : RowOrth 5 M5 (26364190140431 ^ 2) := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

theorem M5_isEulerMagic : IsEulerMagic 5 M5 (26364190140431 ^ 2) :=
  ⟨by norm_num, M5_rowOrth, by decide, by decide⟩

theorem M5_isProper : IsProper 5 M5 := by
  unfold IsProper
  decide

/-- Euler's classical order-4 example, as reproduced by C. Müller,
*On Euler's magic matrices of sizes 3 and 8*, Acta Arith. **222** (2026),
71–82, §1. -/
def M4Euler : Fin 4 → Fin 4 → ℤ :=
  ![![68, -29, 41, -37],
    ![-17, 31, 79, 32],
    ![59, 28, -23, 61],
    ![-11, -77, 8, 49]]

theorem M4Euler_rowOrth : RowOrth 4 M4Euler 8515 := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

theorem M4Euler_isEulerMagic : IsEulerMagic 4 M4Euler 8515 :=
  ⟨by norm_num, M4Euler_rowOrth, by decide, by decide⟩

theorem M4Euler_isProper : IsProper 4 M4Euler := by
  unfold IsProper
  decide

end EulerMagic6
