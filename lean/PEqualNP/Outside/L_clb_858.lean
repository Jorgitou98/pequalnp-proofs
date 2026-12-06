import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

open Finset

namespace PEqualNP.Outside.L_clb_858

def ipSign (n : ℕ) (x y : Fin n → Bool) : ℤ :=
  (-1) ^ (univ.filter (fun i : Fin n => x i = true ∧ y i = true)).card

theorem ipSign_eq_prod (n : ℕ) (x y : Fin n → Bool) :
    ipSign n x y = ∏ i : Fin n, (if x i = true ∧ y i = true then (-1 : ℤ) else 1) := by
  unfold ipSign
  rw [Finset.prod_ite]
  simp

theorem ipSign_orth (n : ℕ) (y y' : Fin n → Bool) :
    ∑ x : Fin n → Bool, ipSign n x y * ipSign n x y' = if y = y' then (2 : ℤ) ^ n else 0 := by
  have h1 : ∀ x : Fin n → Bool, ipSign n x y * ipSign n x y' =
      ∏ i : Fin n, ((if x i = true ∧ y i = true then (-1 : ℤ) else 1) *
        (if x i = true ∧ y' i = true then (-1 : ℤ) else 1)) := by
    intro x
    rw [ipSign_eq_prod, ipSign_eq_prod, ← Finset.prod_mul_distrib]
  simp_rw [h1]
  have h2 := Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset Bool))
    (fun (i : Fin n) (b : Bool) => (if b = true ∧ y i = true then (-1 : ℤ) else 1) *
        (if b = true ∧ y' i = true then (-1 : ℤ) else 1))
  rw [Fintype.piFinset_univ] at h2
  rw [← h2]
  have h3 : ∀ i : Fin n, (∑ b : Bool, (if b = true ∧ y i = true then (-1 : ℤ) else 1) *
        (if b = true ∧ y' i = true then (-1 : ℤ) else 1)) = if y i = y' i then 2 else 0 := by
    intro i
    cases y i <;> cases y' i <;> simp
  simp_rw [h3]
  rw [Finset.prod_ite_zero]
  by_cases h : y = y'
  · subst h; simp
  · have : ¬ ∀ i ∈ (univ : Finset (Fin n)), y i = y' i :=
      fun hh => h (funext fun i => hh i (mem_univ i))
    simp only [ite_eq_right this, ite_eq_right h]

theorem energy (n : ℕ) (B : Finset (Fin n → Bool)) :
    ∑ x : Fin n → Bool, (∑ y ∈ B, ipSign n x y) ^ 2 = (B.card : ℤ) * 2 ^ n := by
  simp_rw [sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  have each : ∀ y ∈ B,
      ∑ x : Fin n → Bool, ∑ z ∈ B, ipSign n x y * ipSign n x z = 2 ^ n := by
    intro y hy
    rw [Finset.sum_comm]
    simp_rw [ipSign_orth]
    simp [hy]
  rw [Finset.sum_congr rfl each]
  simp

end PEqualNP.Outside.L_clb_858

open PEqualNP.Outside.L_clb_858

theorem PEqualNP.Outside.L_clb_858 : ∀ (n V : ℕ) (a : (Fin n → Bool) → Fin V) (g : Fin V → (Fin n → Bool) → Bool),
  (∑ x : Fin n → Bool, ∑ y : Fin n → Bool, (if g (a x) y = true then (-1 : ℤ) ^ (Finset.univ.filter (fun i : Fin n => x i = true ∧ y i = true)).card else 0)) ^ 2 ≤ (V : ℤ) * 2 ^ (3 * n) := by
  intro n V a g
  classical
  let B (v : Fin V) := univ.filter (fun y : Fin n → Bool => g v y = true)
  let T (v : Fin V) (x : Fin n → Bool) := ∑ y ∈ B v, ipSign n x y
  have row (x : Fin n → Bool) :
      (∑ y : Fin n → Bool, if g (a x) y = true then
        (-1 : ℤ) ^ (univ.filter (fun i : Fin n => x i = true ∧ y i = true)).card
        else 0) = T (a x) x := by
    simp only [T, B, Finset.sum_filter, ipSign]
  simp_rw [row]
  have budget (v : Fin V) : (B v).card ≤ 2 ^ n := by
    simpa using Finset.card_le_univ (B v)
  have total : (∑ x : Fin n → Bool, T (a x) x ^ 2) ≤
      ∑ v : Fin V, (2 : ℤ) ^ n * 2 ^ n := by
    calc
      _ ≤ ∑ x : Fin n → Bool, ∑ v : Fin V, T v x ^ 2 := by
        apply Finset.sum_le_sum
        intro x _
        exact Finset.single_le_sum (f := fun v : Fin V => T v x ^ 2)
          (fun v _ => sq_nonneg _) (mem_univ (a x))
      _ = ∑ v : Fin V, ∑ x : Fin n → Bool, T v x ^ 2 := Finset.sum_comm
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro v _
        change (∑ x : Fin n → Bool, (∑ y ∈ B v, ipSign n x y) ^ 2) ≤ _
        rw [energy]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast budget v) (by positivity)
  calc
    _ ≤ (2 : ℤ) ^ n * ∑ x : Fin n → Bool, T (a x) x ^ 2 := by
      simpa using (sq_sum_le_card_mul_sum_sq
        (s := (univ : Finset (Fin n → Bool))) (f := fun x => T (a x) x))
    _ ≤ (2 : ℤ) ^ n * (∑ v : Fin V, (2 : ℤ) ^ n * 2 ^ n) :=
      mul_le_mul_of_nonneg_left total (by positivity)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [show 3 * n = n + n + n by omega, pow_add, pow_add]
      ring
