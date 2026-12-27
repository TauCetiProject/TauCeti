/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Polynomial.Content
public import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.Polynomial.DegreeLT

/-!
# Multiplication maps on polynomials of bounded degree

Two linear maps between the spaces `K[X]_n = Polynomial.degreeLT K n`:

* `Polynomial.mulMod hf g`: for a nonzero `f` over a field, the multiplication by `g` modulo `f`,
  an endomorphism of `K[X]_(deg f)`. For monic `f` it is
  `Polynomial.mulModByMonic` (see `Polynomial.mulModByMonic_eq_mulMod`); here `f` need not be
  monic.
* `Polynomial.mulLeftDegreeLT d n`: the multiplication by `d`, from `R[X]_(n - deg d)` to
  `R[X]_n`, injective for `d ≠ 0` without zero divisors.

## Main results

* `Polynomial.range_mulMod`: the range of the multiplication by `g` modulo `f` consists of the
  multiples of `gcd(f, g)` of degree less than `deg f`, that is, it is the range of
  `Polynomial.mulLeftDegreeLT (gcd f g) (deg f)`.
* `Polynomial.finrank_range_mulMod`: so that range has dimension `deg f - deg gcd(f, g)`.
-/

public section

namespace Polynomial

section MulLeft

variable {R : Type*} [CommSemiring R]

/-- Multiplication by `d`, from the polynomials of degree less than `n - deg d` to those of degree
less than `n`. -/
noncomputable def mulLeftDegreeLT (d : R[X]) (n : ℕ) :
    degreeLT R (n - d.natDegree) →ₗ[R] degreeLT R n :=
  (LinearMap.mulLeft R d).restrict fun _ hs ↦ mul_mem_degreeLT_of_natDegree_le le_rfl hs

@[simp]
theorem mulLeftDegreeLT_apply_coe (d : R[X]) (n : ℕ) (s : degreeLT R (n - d.natDegree)) :
    (mulLeftDegreeLT d n s : R[X]) = d * s :=
  (rfl)

end MulLeft

/-- Without zero divisors, multiplication by a nonzero `d` is injective. -/
theorem mulLeftDegreeLT_injective {R : Type*} [CommRing R] [NoZeroDivisors R] {d : R[X]}
    (hd : d ≠ 0) (n : ℕ) : Function.Injective (mulLeftDegreeLT d n) := fun _ _ h ↦
  Subtype.ext (mul_left_cancel₀ hd (congrArg Subtype.val h))

variable {K : Type*} [Field K] {f : K[X]} (hf : f ≠ 0) (g : K[X])

/-- Multiplication by `g` modulo `f`, as a `K`-linear endomorphism of the polynomials of degree
less than `deg f`. -/
noncomputable def mulMod : degreeLT K f.natDegree →ₗ[K] degreeLT K f.natDegree where
  toFun h := ⟨h * g % f, (mem_degreeLT_natDegree_iff hf).2 (degree_mod_lt _ hf)⟩
  map_add' h₁ h₂ := Subtype.ext (by simp only [Submodule.coe_add, add_mul, add_mod])
  map_smul' c h := Subtype.ext (by
    simp only [SetLike.val_smul, RingHom.id_apply, smul_mul_assoc, mod_def, smul_modByMonic])

@[simp]
theorem mulMod_apply_coe (h : degreeLT K f.natDegree) : (mulMod hf g h : K[X]) = h * g % f :=
  (rfl)

/-- The range of the multiplication by `g` modulo `f` consists of the multiples of `gcd(f, g)` of
degree less than `deg f`. -/
theorem range_mulMod [DecidableEq K] :
    LinearMap.range (mulMod hf g) = LinearMap.range (mulLeftDegreeLT (gcd f g) f.natDegree) := by
  apply le_antisymm
  · rintro _ ⟨h, rfl⟩
    -- `h g % f` is a multiple `d s` of `d = gcd(f, g)`, since `d ∣ f` and `d ∣ h g`.
    obtain ⟨s, hs⟩ : gcd f g ∣ (h : K[X]) * g % f :=
      (EuclideanDomain.dvd_mod_iff (gcd_dvd_left f g)).2
        (dvd_mul_of_dvd_right (gcd_dvd_right f g) _)
    have hmem : gcd f g * s ∈ degreeLT K f.natDegree := hs ▸ (mulMod hf g h).property
    refine ⟨⟨s, (mul_mem_degreeLT_iff (gcd_ne_zero_of_left hf)).1 hmem⟩, Subtype.ext ?_⟩
    rw [mulLeftDegreeLT_apply_coe, mulMod_apply_coe, hs]
  · rintro _ ⟨s, rfl⟩
    -- With `d = f x + g y`, the multiple `d s` is the image of `s y % f`.
    obtain ⟨x, y, hxy⟩ := exists_gcd_eq_mul_add_mul f g
    refine ⟨mulMod hf y ⟨s, degreeLT_mono (Nat.sub_le _ _) s.property⟩, Subtype.ext ?_⟩
    have hdvd : f ∣ (s * y % f) * g - gcd f g * s :=
      ⟨-(s * y / f * g + x * s), by
        rw [EuclideanDomain.mod_eq_sub_mul_div]
        linear_combination (-(s : K[X])) * hxy⟩
    have hdeg : (gcd f g * s).degree < f.degree := (mem_degreeLT_natDegree_iff hf).1
      (mul_mem_degreeLT_of_natDegree_le le_rfl s.property)
    rw [mulMod_apply_coe, mulMod_apply_coe, mulLeftDegreeLT_apply_coe, mod_eq_of_dvd_sub hdvd,
      (mod_eq_self_iff hf).2 hdeg]

/-- The range of the multiplication by `g` modulo `f` has dimension `deg f - deg gcd(f, g)`. -/
theorem finrank_range_mulMod [DecidableEq K] :
    Module.finrank K (LinearMap.range (mulMod hf g)) = f.natDegree - (gcd f g).natDegree := by
  rw [range_mulMod, LinearMap.finrank_range_of_inj
    (mulLeftDegreeLT_injective (gcd_ne_zero_of_left hf) _), finrank_degreeLT]

end Polynomial
