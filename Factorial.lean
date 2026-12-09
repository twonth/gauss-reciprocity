import LocalRoots
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Sqrt

/-!
# Factorial

Part of the formalization of *Gauss's first proof of Quadratic Reciprocity,
remastered* by David B. Leep and Paul Pollack (paper/gauss-reciprocity.pdf).

Section 4, proof of Proposition 4: 0 < N < (m+1)! and (m+1)! divides N.
Here h = (m+1)/2 and A = (P-1)/4, so product h A is the paper's N.
Equation (5) is implemented using a product of consecutive integers; translating
its starting point modulo the factorial avoids requiring the root k to exceed m.
-/

namespace Gauss

/-- Product of n consecutive integers starting at a. -/
private def block (a : ℤ) : ℕ → ℤ
  | 0 => 1
  | n+1 => block a n * (a+n)

private lemma block_left (a : ℤ) (n : ℕ) : block a (n+1) = a*block (a+1) n := by
  induction n with
  | zero => simp [block]
  | succ n ih =>
    rw [block, ih]; change _ = a*(block (a+1) n * (a+1+n))
    push_cast; ring

private lemma block_nat (a n : ℕ) : block a n = (a.ascFactorial n : ℕ) := by
  induction n with
  | zero => simp [block]
  | succ n ih => rw [block,ih,Nat.ascFactorial_succ]; push_cast; ring

private lemma block_congr {a b M : ℤ} (e : a ≡ b [ZMOD M]) (n : ℕ) :
    block a n ≡ block b n [ZMOD M] := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih.mul (e.add (Int.ModEq.refl _))

private lemma factorial_dvd_block (a : ℤ) (n : ℕ) : (n.factorial:ℤ) ∣ block a n := by
  let M : ℤ := n.factorial
  let b := (a%M).toNat
  have pos : 0<M := by dsimp [M]; exact_mod_cast n.factorial_pos
  have eq : (b:ℤ) = a%M := Int.toNat_of_nonneg (Int.emod_nonneg _ pos.ne')
  have cong : (b:ℤ) ≡ a [ZMOD M] := by rw [eq]; exact Int.mod_modEq _ _
  have div : M ∣ block (b:ℤ) n := by dsimp [M]; rw [block_nat]; exact_mod_cast Nat.factorial_dvd_ascFactorial b n
  exact Int.modEq_zero_iff_dvd.mp ((block_congr cong n).symm.trans (Int.modEq_zero_iff_dvd.mpr div))

/-- With A=(P-1)/4 the i-th factor is (P-(2i+1)^2)/4. -/
private def product (h : ℕ) (A : ℤ) :=
  ∏ i ∈ Finset.range h, (A-(i:ℤ)*(i+1))

private lemma pair_factors (h : ℕ) (t : ℤ) :
    product h (t*(t+1)) = block (t-h+1) (2*h) := by
  induction h with
  | zero => simp [product,block]
  | succ h ih =>
    rw [show 2*(h+1) = (2*h+1)+1 by omega, block, block_left]
    push_cast
    rw [show t-((h:ℤ)+1)+1+1=t-h+1 by ring]
    rw [← ih]
    simp only [product,Finset.prod_range_succ]
    ring

private lemma product_congr {A B M : ℤ} (eq : A ≡ B [ZMOD M]) (h : ℕ) :
    product h A ≡ product h B [ZMOD M] := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [product, Finset.prod_range_succ] at *
    exact ih.mul (eq.sub (Int.ModEq.refl _))

/-- The factorial contradiction at the heart of the Tate--Leep argument. -/
theorem factorial_contradiction {P A : ℤ} {h : ℕ} (hp : P=4*A+1) (hh : 0<h)
    (lo : (2*(h:ℤ)-1)^2 < P) (hi : P < (2*(h:ℤ)+1)^2)
    (root : HasRoot P (4*((2*h).factorial:ℤ))) : False := by
  let M : ℤ := (2*h).factorial
  have positive (i : ℕ) (mem : i ∈ Finset.range h) : 0 < A-(i:ℤ)*(i+1) := by
    have le : (i:ℤ)+1 ≤ h := by exact_mod_cast Finset.mem_range.mp mem
    nlinarith [mul_nonneg (sub_nonneg.mpr le) (show 0 ≤ (h:ℤ)+i by positivity)]
  have low : 0 < product h A := Finset.prod_pos positive
  have up : product h A < M := by
    calc product h A < product h ((h:ℤ)*(h+1)) :=
           Finset.prod_lt_prod_of_nonempty₀ positive (fun i _ => by nlinarith) (Finset.nonempty_range_iff.mpr hh.ne')
         _ = M := by
           rw [pair_factors, sub_self, zero_add]
           change block ((1:ℕ):ℤ) _ = _
           rw [block_nat,Nat.one_ascFactorial]
  obtain ⟨k,c,hc⟩ := root
  have parity := Int.sq_emod_four k
  have four : (4:ℤ) ∣ P-k^2 := ⟨M*c,by dsimp [M]; linear_combination hc⟩
  have oddk : k%2=1 := by omega
  let t := k/2
  have kt : k=2*t+1 := by dsimp [t]; omega
  have eq : t*(t+1) ≡ A [ZMOD M] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨c, ?_⟩
    rw [kt,hp] at hc
    dsimp [M]; linarith only [show 4*(A-t*(t+1))=4*((2*h).factorial:ℤ)*c by linear_combination hc]
  have mult : M ∣ product h (t*(t+1)) := by rw [pair_factors]; exact factorial_dvd_block _ _
  have div := Int.modEq_zero_iff_dvd.mp ((product_congr eq h).symm.trans (Int.modEq_zero_iff_dvd.mpr mult))
  exact (not_le_of_gt up) (Int.le_of_dvd low div)

end Gauss
