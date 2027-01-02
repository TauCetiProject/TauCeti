/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Subgroup.BiInvariant
public import TauCeti.RepresentationTheory.Character.Spherical
public import TauCeti.RepresentationTheory.HeckeAlgebra.Spherical.LinearCharacter
import TauCeti.Algebra.Group.Subgroup.Conjugates
import TauCeti.GroupTheory.QuotientGroup.Basic
import TauCeti.RepresentationTheory.Character.Spherical.Integral
import TauCeti.RepresentationTheory.HeckeOperator.Coinduced
import TauCeti.RepresentationTheory.Induction.Mackey.Subgroup

/-!
# The spherical function of a character of the Hecke algebra

Let `K` be a subgroup of a group `G` such that every double coset of `K` is a finite union of left
cosets, and let `χ` be a character of the algebra of Hecke functions of `(G, K)` with values in a
field `A`. The *spherical function* of `χ` is the function on `G` with

`φ g = [K : K ∩ g K g⁻¹]⁻¹ * χ (1_{K g K})`,

the value of `χ` at the indicator function of `K g K`, multiplied by the inverse of the number of
left cosets of `K` in `K g K`. If this number is zero in `A`, then `φ g = 0`, as `0⁻¹ = 0`. The
function `φ` is bi-invariant under `K` and has the value `1` at `1`. If the indices
`[K : K ∩ g K g⁻¹]` are all nonzero in `A`, for instance if `A` has characteristic zero, then `χ` is
recovered from `φ` by `χ f = ∑ f q * φ q`, summing over `G ⧸ K`, and `φ` satisfies a functional
equation: `φ x * φ y` is the average of `φ (x r)` over the left cosets `r K` in `K y K`.

Spherical functions are the matrix coefficients of spherical vectors. If the Hecke algebra acts on
the `K`-fixed vectors of a representation `π` through `χ`, and if `[K : K ∩ g K g⁻¹]` is nonzero in
`A`, then `l (π g v) = φ g • l v` for every `K`-fixed vector `v` and every `K`-invariant linear map
`l`. The identity `[K : K ∩ g K g⁻¹] • l (π g v) = χ (1_{K g K}) • l v` needs no such condition
(`Representation.HasSphericalCharacter.relIndex_smul_map_apply`).

For a finite subgroup `K`, `Representation.sphericalFunction` is defined as the average of the
character of a representation over a coset of `K`. The two definitions agree for a
finite-dimensional representation over a field in which the order of `K` is invertible, if the
`K`-fixed vectors form a line (`Representation.HasSphericalCharacter.sphericalFunction_eq`).

## Main definitions

* `AlgHom.sphericalFunction`: the spherical function of a character.

## Main results

* `AlgHom.sphericalFunction_mul_of_mem_normalizer`: `φ (z x) = φ z * φ x` if `z` normalizes `K`.
* `AlgHom.apply_eq_finsum_mul_sphericalFunction`: the character is summation against its spherical
  function, if all the indices are nonzero in `A`. In particular the spherical function determines
  it (`AlgHom.sphericalFunction_injective`).
* `AlgHom.finsum_mul_sphericalFunction_mul`: the spherical function is an eigenfunction of the Hecke
  algebra, under the same condition.
* `AlgHom.sum_sphericalFunction_mul_of_isCosetSystem`: the functional equation, under the same
  condition.
* `Representation.HasSphericalCharacter.map_apply_eq_sphericalFunction_smul`: matrix coefficients of
  spherical vectors are multiples of the spherical function, at every `g` for which
  `[K : K ∩ g K g⁻¹]` is nonzero in the coefficients.
* `Representation.HasSphericalCharacter.apply_eq_sphericalFunction_smul_of_mem_normalizer`: elements
  that normalize `K` act on the `K`-fixed vectors through the spherical function.
* `Representation.HasSphericalCharacter.sphericalFunction_ofLinearCharacter`: the spherical function
  of a linear character of `G` trivial on `K` is this linear character, at every `g` for which
  `[K : K ∩ g K g⁻¹]` is nonzero in the coefficients.

## References

* I. G. Macdonald, *Spherical functions on a group of p-adic type*, Publ. Ramanujan Inst. 2 (1971),
  Chapter I.
* P. Cartier, *Representations of p-adic groups: a survey*, Proc. Sympos. Pure Math. 33.1 (1979),
  §4.3.
-/

public section

open TauCeti DoubleCoset Subgroup.HeckeFunctionAlgebra
open scoped Pointwise

namespace AlgHom

variable {G A : Type*} [Group G] {K : Subgroup G} [Semifield A]
  [FiniteStabilizerOrbits G (G ⧸ K)]

/-- The **spherical function** of a character `χ` of the algebra of Hecke functions of `(G, K)`: its
value at `g` is `[K : K ∩ g K g⁻¹]⁻¹ * χ (1_{K g K})`, the value of `χ` at the indicator function of
`K g K` multiplied by the inverse of the number of left cosets of `K` in `K g K`. It is `0` if this
number is zero in `A`. -/
noncomputable def sphericalFunction (χ : K.HeckeFunctionAlgebra A →ₐ[A] A) (g : G) : A :=
  ((ConjAct.toConjAct g • K).relIndex K : A)⁻¹ * χ (indicatorDoubleCoset K A g)

variable (χ : K.HeckeFunctionAlgebra A →ₐ[A] A)

theorem sphericalFunction_apply (g : G) :
    χ.sphericalFunction g =
      ((ConjAct.toConjAct g • K).relIndex K : A)⁻¹ * χ (indicatorDoubleCoset K A g) :=
  (rfl)

/-- The spherical function has the value `1` at the identity. -/
@[simp]
theorem sphericalFunction_one : χ.sphericalFunction 1 = 1 := by
  simp [sphericalFunction_apply]

/-- The spherical function is constant on the double cosets of `K`. -/
theorem sphericalFunction_eq_of_mem_doubleCoset {g g' : G} (h : g' ∈ doubleCoset g K K) :
    χ.sphericalFunction g' = χ.sphericalFunction g := by
  rw [sphericalFunction_apply, sphericalFunction_apply, indicatorDoubleCoset_eq_of_mem h]
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_doubleCoset.1 h
  have hindex : (ConjAct.toConjAct (a * g * b) • K).relIndex K =
      (ConjAct.toConjAct g • K).relIndex K := by
    simpa only [mackeySubgroup_def, Subgroup.inf_relIndex_left,
      Subgroup.toConjAct_smul_eq_mulAut_conj_smul] using
      relIndex_mackeySubgroup_conj (s := g) ha hb
  rw [hindex]

/-- The spherical function is invariant under `K` on both sides. -/
theorem biInvariant_sphericalFunction : K.BiInvariant χ.sphericalFunction :=
  K.biInvariant_iff.2 fun a b _ ↦ sphericalFunction_eq_of_mem_doubleCoset χ
    (mem_doubleCoset.2 ⟨a, a.property, b, b.property, rfl⟩)

/-- The spherical function is multiplicative in a factor that normalizes `K`, for instance a central
one. -/
theorem sphericalFunction_mul_of_mem_normalizer {z : G} (hz : z ∈ Subgroup.normalizer (K : Set G))
    (x : G) : χ.sphericalFunction (z * x) = χ.sphericalFunction z * χ.sphericalFunction x := by
  have hindex : (ConjAct.toConjAct (z * x) • K).relIndex K =
      (ConjAct.toConjAct x • K).relIndex K := by
    have h := Subgroup.isCosetSystem_out_mul K K x
    rw [← h.natCard_eq_relIndex, ← (h.mul_left_of_mem_normalizer hz).natCard_eq_relIndex]
  rw [sphericalFunction_apply, sphericalFunction_apply, sphericalFunction_apply, hindex,
    ← indicatorDoubleCoset_mul_indicatorDoubleCoset_of_mem_normalizer hz, map_mul,
    Subgroup.conjAct_pointwise_smul_iff.2 hz, Subgroup.relIndex_self, Nat.cast_one, inv_one,
    one_mul, mul_left_comm]

variable {χ}

/-- The value of `χ` at the indicator function of `K g K` in terms of its spherical function. -/
theorem relIndex_mul_sphericalFunction {g : G}
    (hg : ((ConjAct.toConjAct g • K).relIndex K : A) ≠ 0) :
    (ConjAct.toConjAct g • K).relIndex K * χ.sphericalFunction g =
      χ (indicatorDoubleCoset K A g) := by
  rw [sphericalFunction_apply, mul_inv_cancel_left₀ hg]

variable (χ) in
/-- The spherical function as a `K`-fixed vector of the representation of `G` by right translations
on the left `K`-invariant functions. -/
private noncomputable def sphericalVector :
    ↥(Representation.coindV K.subtype (Representation.trivial A K A)) :=
  ⟨χ.sphericalFunction, Representation.mem_coindV.2 fun k x ↦ by
    simpa only [Representation.trivial_apply, Subgroup.subtype_apply] using
      (biInvariant_sphericalFunction χ).mul_left x k.property⟩

private theorem sphericalVector_val : (sphericalVector χ).val = χ.sphericalFunction := rfl

private theorem sphericalVector_fixed (k : G) (hk : k ∈ K) :
    Representation.coind K.subtype (Representation.trivial A K A) k (sphericalVector χ) =
      sphericalVector χ :=
  Subtype.ext <| funext fun x ↦ by
    simpa only [Representation.coe_coind_apply, sphericalVector_val] using
      (biInvariant_sphericalFunction χ).mul_right x hk

/-- The value at `x` of the Hecke operator of `f` on the spherical vector. -/
private theorem heckeOp_sphericalVector_apply (f : K.HeckeFunctionAlgebra A) (x : G) :
    ((Representation.coind K.subtype (Representation.trivial A K A)).heckeOp K f
      (sphericalVector χ)).val x = ∑ᶠ q : G ⧸ K, f q.out * χ.sphericalFunction (x * q.out) := by
  rw [← Representation.heckeOperator_apply_eq_heckeOp _ f.isHeckeFunction.finite_support,
    Representation.heckeOperator_coind_apply f.isHeckeFunction.finite_support]
  simp only [sphericalVector_val, smul_eq_mul]

/-- **A character of the Hecke algebra is summation against its spherical function**:
`χ f = ∑ f q * φ q` over the left cosets of `K`. -/
theorem apply_eq_finsum_mul_sphericalFunction
    (hK : ∀ g : G, ((ConjAct.toConjAct g • K).relIndex K : A) ≠ 0) (f : K.HeckeFunctionAlgebra A) :
    χ f = ∑ᶠ q : G ⧸ K, f q.out * χ.sphericalFunction q.out := by
  -- the right side is the value at `1` of the action of `f` on the spherical vector
  let π := Representation.coind K.subtype (Representation.trivial A K A)
  let v : Representation.weightSpace (π.comp K.subtype) 1 := ⟨sphericalVector χ,
    Representation.mem_weightSpace_comp_subgroup_subtype_one_iff.2 sphericalVector_fixed⟩
  let L : K.HeckeFunctionAlgebra A →ₗ[A] A :=
    (Representation.coindEvalOne K.subtype (Representation.trivial A K A)).toLinearMap ∘ₗ
      Submodule.subtype _ ∘ₗ LinearMap.applyₗ v ∘ₗ (π.heckeAction K).toLinearMap
  have hL (f : K.HeckeFunctionAlgebra A) :
      L f = ∑ᶠ q : G ⧸ K, f q.out * χ.sphericalFunction q.out := by
    simpa [L, π, v] using heckeOp_sphericalVector_apply (χ := χ) f 1
  have hχ : χ.toLinearMap = L := linearMap_ext fun g ↦ by
    rw [AlgHom.toLinearMap_apply, ← relIndex_mul_sphericalFunction (hK g)]
    simpa [L, π, v, sphericalVector_val] using
      (Representation.doubleCosetOperator_coind_trivial_apply_one v.property g).symm
  rw [← hL, ← hχ, AlgHom.toLinearMap_apply]

/-- A character of the Hecke algebra is determined by its spherical function. -/
theorem sphericalFunction_injective
    (hK : ∀ g : G, ((ConjAct.toConjAct g • K).relIndex K : A) ≠ 0) :
    Function.Injective (sphericalFunction : (K.HeckeFunctionAlgebra A →ₐ[A] A) → G → A) :=
  fun χ ψ h ↦ AlgHom.ext fun f ↦ by
    rw [apply_eq_finsum_mul_sphericalFunction hK, apply_eq_finsum_mul_sphericalFunction hK, h]

/-- The spherical function is an eigenvector of the Hecke algebra, on which it acts by `χ`. -/
private theorem heckeOp_sphericalVector
    (hK : ∀ g : G, ((ConjAct.toConjAct g • K).relIndex K : A) ≠ 0) (f : K.HeckeFunctionAlgebra A) :
    (Representation.coind K.subtype (Representation.trivial A K A)).heckeOp K f
      (sphericalVector χ) = χ f • sphericalVector χ := by
  set π := Representation.coind K.subtype (Representation.trivial A K A)
  have hone (f : K.HeckeFunctionAlgebra A) : (π.heckeOp K f (sphericalVector χ)).val 1 = χ f := by
    rw [heckeOp_sphericalVector_apply, apply_eq_finsum_mul_sphericalFunction hK]
    simp
  refine Subtype.ext (funext fun x ↦ mul_left_cancel₀ (hK x) ?_)
  -- compare the values at `1` of the Hecke operator of `1_{K x K} * f`
  set w := π.heckeOp K f (sphericalVector χ)
  have hwK (k : G) (hk : k ∈ K) : π k w = w :=
    π.heckeOp_mem_fixed f.isHeckeFunction sphericalVector_fixed hk
  have hmul : (π.doubleCosetOperator K x w).val 1 = χ (indicatorDoubleCoset K A x) * χ f := by
    rw [← map_mul, ← hone, heckeOp_mul _ _ _ sphericalVector_fixed,
      Representation.heckeOp_indicatorDoubleCoset]
  have hval : (π.doubleCosetOperator K x w).val 1 =
      (ConjAct.toConjAct x • K).relIndex K * w.val x := by
    simpa using Representation.doubleCosetOperator_coind_trivial_apply_one
      (Representation.mem_weightSpace_comp_subgroup_subtype_one_iff.2 hwK) x
  rw [← hval, hmul, ← relIndex_mul_sphericalFunction (hK x), mul_assoc, mul_comm _ (χ f)]
  simp [sphericalVector_val]

/-- **The spherical function is an eigenfunction of the Hecke algebra**: the sum of
`f q * φ (x q)` over the left cosets `q` of `K` is `χ f * φ x`. -/
theorem finsum_mul_sphericalFunction_mul
    (hK : ∀ g : G, ((ConjAct.toConjAct g • K).relIndex K : A) ≠ 0) (f : K.HeckeFunctionAlgebra A)
    (x : G) :
    ∑ᶠ q : G ⧸ K, f q.out * χ.sphericalFunction (x * q.out) = χ f * χ.sphericalFunction x := by
  rw [← heckeOp_sphericalVector_apply, heckeOp_sphericalVector hK]
  simp [sphericalVector_val]

/-- **The functional equation of a spherical function.** The sum of `φ (x r)` over representatives
`r` of the left cosets of `K` in `K y K` is `[K : K ∩ y K y⁻¹] * (φ x * φ y)`. -/
theorem sum_sphericalFunction_mul_of_isCosetSystem
    (hK : ∀ g : G, ((ConjAct.toConjAct g • K).relIndex K : A) ≠ 0) (x : G) {y : G} {ι : Type*}
    [Fintype ι] {r : ι → G} (hr : K.IsCosetSystem K y r) :
    ∑ i, χ.sphericalFunction (x * r i) =
      (ConjAct.toConjAct y • K).relIndex K * (χ.sphericalFunction x * χ.sphericalFunction y) := by
  have h := congrArg (fun F ↦ F.val x)
    (heckeOp_sphericalVector (χ := χ) hK (indicatorDoubleCoset K A y))
  rw [Representation.heckeOp_indicatorDoubleCoset,
    Representation.doubleCosetOperator_apply_eq_finsum_of_isCosetSystem hr
      (Representation.mem_weightSpace_comp_subgroup_subtype_one_iff.2 sphericalVector_fixed),
    finsum_eq_sum_of_fintype, ← relIndex_mul_sphericalFunction (hK y)] at h
  calc ∑ i, χ.sphericalFunction (x * r i)
      = (∑ i, Representation.coind K.subtype (Representation.trivial A K A) (r i)
          (sphericalVector χ)).val x := by
        simp [sphericalVector_val]
    _ = (ConjAct.toConjAct y • K).relIndex K * χ.sphericalFunction y * χ.sphericalFunction x := by
        simp [h, sphericalVector_val]
    _ = _ := by rw [mul_assoc, mul_comm (χ.sphericalFunction y)]

end AlgHom

namespace Representation

variable {G : Type*} [Group G] {K : Subgroup G}

/-- **Matrix coefficients of spherical vectors are spherical functions.** Let the Hecke algebra act
on the `K`-fixed vectors of `π` through `χ`, let `v` be `K`-fixed and let `l` be a `K`-invariant
linear map. If `[K : K ∩ g K g⁻¹]` is nonzero in `A`, then `l (π g v) = φ g • l v`, for the
spherical function `φ` of `χ`. See `Representation.HasSphericalCharacter.relIndex_smul_map_apply`
for an identity without this condition. -/
theorem HasSphericalCharacter.map_apply_eq_sphericalFunction_smul
    [FiniteStabilizerOrbits G (G ⧸ K)] {A V M : Type*} [Semifield A]
    [AddCommMonoid V] [Module A V] [AddCommMonoid M] [Module A M] {π : Representation A G V}
    {χ : K.HeckeFunctionAlgebra A →ₐ[A] A} (h : π.HasSphericalCharacter K χ) {v : V}
    (hv : v ∈ weightSpace (π.comp K.subtype) 1) (l : V →ₗ[A] M)
    (hl : ∀ k ∈ K, ∀ w, l (π k w) = l w) {g : G}
    (hg : ((ConjAct.toConjAct g • K).relIndex K : A) ≠ 0) :
    l (π g v) = χ.sphericalFunction g • l v := by
  rw [AlgHom.sphericalFunction_apply, mul_smul, ← h.relIndex_smul_map_apply hv l hl,
    ← Nat.cast_smul_eq_nsmul A, inv_smul_smul₀ hg]

/-- Let the Hecke algebra act on the `K`-fixed vectors of `π` through a character with spherical
function `φ`. An element `z` that normalizes `K`, for instance a central one, acts on the `K`-fixed
vectors as the scalar `φ z`. -/
theorem HasSphericalCharacter.apply_eq_sphericalFunction_smul_of_mem_normalizer
    [FiniteStabilizerOrbits G (G ⧸ K)] {A V : Type*} [Semifield A] [AddCommMonoid V] [Module A V]
    {π : Representation A G V} {χ : K.HeckeFunctionAlgebra A →ₐ[A] A}
    (h : π.HasSphericalCharacter K χ) {v : V} (hv : v ∈ weightSpace (π.comp K.subtype) 1) {z : G}
    (hz : z ∈ Subgroup.normalizer (K : Set G)) : π z v = χ.sphericalFunction z • v := by
  rw [AlgHom.sphericalFunction_apply, Subgroup.conjAct_pointwise_smul_iff.2 hz,
    Subgroup.relIndex_self, Nat.cast_one, inv_one, one_mul,
    ← ((π.hasSphericalCharacter_iff K χ).1 h).2 _ v hv, heckeOp_indicatorDoubleCoset,
    doubleCosetOperator_apply_of_mem_normalizer hz hv]

/-- The spherical function attached to the line of a linear character `χ` of `G` has the value `χ g`
at every `g` for which `[K : K ∩ g K g⁻¹]` is nonzero in `A`. Here `χ` is trivial on `K`, as its
line has a spherical character. -/
theorem HasSphericalCharacter.sphericalFunction_ofLinearCharacter
    [FiniteStabilizerOrbits G (G ⧸ K)] {A : Type*} [Semifield A]
    {χ : G →* Aˣ} {θ : K.HeckeFunctionAlgebra A →ₐ[A] A}
    (h : (ofLinearCharacter χ).HasSphericalCharacter K θ) {g : G}
    (hg : ((ConjAct.toConjAct g • K).relIndex K : A) ≠ 0) :
    θ.sphericalFunction g = χ g := by
  rw [AlgHom.sphericalFunction_apply,
    h.apply_indicatorDoubleCoset_ofLinearCharacter
      (exists_hasSphericalCharacter_ofLinearCharacter_iff.1 ⟨θ, h⟩), inv_mul_cancel_left₀ hg]

/-- **Comparison with finite groups.** Let `K` be a finite subgroup of order invertible in `k`, and
let `ρ` be a finite-dimensional representation with a line of `K`-fixed vectors, on which the Hecke
algebra acts through `χ`. The spherical function of `χ` is the average of the character of `ρ` over
the cosets of `K`. -/
theorem HasSphericalCharacter.sphericalFunction_eq {k V : Type*} [Field k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] {ρ : Representation k G V} [Fintype K]
    (hK : (Fintype.card K : k) ≠ 0)
    (hρ : Module.finrank k (invariants (ρ.comp K.subtype)) ≤ 1)
    {χ : K.HeckeFunctionAlgebra k →ₐ[k] k} (h : ρ.HasSphericalCharacter K χ) :
    χ.sphericalFunction = ρ.sphericalFunction K := by
  funext g
  have := h.nontrivial
  obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : weightSpace (ρ.comp K.subtype) 1)
  have hv0 : v ≠ 0 := by simpa using hv0
  have h1 := ((ρ.hasSphericalCharacter_iff K χ).1 h).2 (indicatorDoubleCoset K k g) v hv
  rw [heckeOp_indicatorDoubleCoset,
    ρ.doubleCosetOperator_apply_eq_sphericalFunction_smul K hK hρ g
      (by rwa [← weightSpace_one])] at h1
  have hcard :
      Nat.card (MulAction.orbit K (g : G ⧸ K)) = (ConjAct.toConjAct g • K).relIndex K := by
    rw [Subgroup.card_orbit_quotientGroup_mk_eq_relIndex_inf, Subgroup.inf_relIndex_left,
      Subgroup.toConjAct_smul_eq_mulAut_conj_smul]
  have hg : ((ConjAct.toConjAct g • K).relIndex K : k) ≠ 0 := fun h0 ↦ hK <| by
    obtain ⟨c, hc⟩ := Subgroup.relIndex_dvd_card (ConjAct.toConjAct g • K) K
    rw [← Nat.card_eq_fintype_card, hc, Nat.cast_mul, h0, zero_mul]
  rw [AlgHom.sphericalFunction_apply, ← smul_left_injective k hv0 h1, hcard,
    inv_mul_cancel_left₀ hg]

end Representation
