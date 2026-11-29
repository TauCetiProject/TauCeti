/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.OfMulAction.Hecke.HeckeSum

/-!
# Coefficient change for Hecke algebras of permutation modules

Let `G` act on a set `S`, and let `f : A →+* B` be a homomorphism of commutative rings. Applying
`f` to the values of a diagonally invariant function `h : S × S → A` whose support is a finite
union of orbits gives such a function with values in `B`: this is the coefficient change
`TauCeti.PermutationHecke.map f : Fun_G(S × S, A) → Fun_G(S × S, B)`. It is `f`-semilinear,
functorial in `f`, multiplicative for the matrix product and unital, so it is a ring homomorphism
`TauCeti.PermutationHecke.mapRingHom f` when `S` has finitely many orbits. It sends the indicator
of an orbit to the indicator of the same orbit, and acts on columns by `Finsupp.mapRange`.

For the Hecke algebra `H(G, U; A)` of level `U` and an `A`-algebra `B`, the right action of `H` on
`U`-invariant vectors (`TauCeti.HeckeAlgebraLevel.rightAction`) commutes with extension of
scalars: if `w` is the `U`-invariant vector `1 ⊗ v` of the base change `B ⊗[A] V`, then
`w * map h = 1 ⊗ (v * h)`. Combined with the comparison
`TauCeti.HeckeAlgebraLevel.heckeSum_heckeTestMap_single_one`, the Hecke sum of the double-coset
Hecke ring applied to `q_w`, evaluated on `δ_1`, is `1 ⊗ (v * [UgU])`: the comparison of the right
action with the Hecke sum is compatible with every commutative coefficient change `A → B`.

## Main definitions

* `TauCeti.PermutationHecke.map f`: the coefficient change `Fun_G(S × S, A) → Fun_G(S × S, B)`.
* `TauCeti.PermutationHecke.mapRingHom f`: the coefficient change as a ring homomorphism.

## Main results

* `TauCeti.PermutationHecke.map_mul`, `TauCeti.PermutationHecke.map_one`: the coefficient change
  is multiplicative and unital.
* `TauCeti.PermutationHecke.map_indicator_orbit`: the coefficient change of an orbit indicator is
  the orbit indicator.
* `TauCeti.PermutationHecke.column_map`: columns change by `Finsupp.mapRange f`.
* `TauCeti.HeckeAlgebraLevel.coe_rightAction_map_baseChange`: the right action commutes with
  extension of scalars.
* `TauCeti.HeckeAlgebraLevel.heckeSum_heckeTestMap_baseChange_single_one`: the Hecke sum of
  `q_{1 ⊗ v}` at `δ_1` is `1 ⊗ (v * [UgU])`.

## References

* D. Treumann and A. Venkatesh, *Functoriality, Smith theory, and the Brauer homomorphism*,
  Ann. of Math. 183 (2016), §2.10, (2.10.1)–(2.10.3), pp. 187–188 (arXiv:1407.2346v1 §2.10).
-/

public section
noncomputable section

open MulAction Representation DoubleCoset TensorProduct

namespace TauCeti

namespace PermutationHecke

variable {G S : Type*} [Group G] [MulAction G S] {A B : Type*} [CommRing A] [CommRing B]
  (f : A →+* B)

/-- **Coefficient change** `Fun_G(S × S, A) → Fun_G(S × S, B)` along `f : A →+* B`: apply `f` to
the values. The support can only shrink, so it is still a finite union of orbits. -/
def map : permutationHeckeModule G S A →ₛₗ[f] permutationHeckeModule G S B where
  toFun h := ⟨f ∘ (h : S × S → A),
    mem_iff.2 ⟨fun g p ↦ congrArg f ((mem_iff.1 h.property).1 g p),
      (mem_iff.1 h.property).2.subset
        (Set.image_mono (Function.support_comp_subset f.map_zero _))⟩⟩
  map_add' h₁ h₂ := Subtype.ext (funext fun p ↦ by simp)
  map_smul' c h := Subtype.ext (funext fun p ↦ by simp)

/-- The values of the coefficient change are the images of the values. -/
@[simp]
theorem coe_map (h : permutationHeckeModule G S A) :
    (map f h : S × S → B) = f ∘ (h : S × S → A) :=
  (rfl)

/-- The coefficient change of the indicator of a diagonal orbit is the indicator of the same
orbit. -/
@[simp]
theorem map_indicator_orbit (p : S × S) :
    map f ⟨Set.indicator (orbit G p) 1, indicator_orbit_mem p⟩ =
      ⟨Set.indicator (orbit G p) 1, indicator_orbit_mem p⟩ := by
  refine Subtype.ext (funext fun q ↦ ?_)
  by_cases hq : q ∈ orbit G p <;> simp [Set.indicator, hq]

/-- The coefficient change along the identity is the identity. -/
@[simp]
theorem map_id (h : permutationHeckeModule G S A) : map (RingHom.id A) h = h :=
  (rfl)

/-- Coefficient changes compose: changing along `f` and then `g` is changing along `g.comp f`. -/
@[simp]
theorem map_map {C : Type*} [CommRing C] (g : B →+* C) (h : permutationHeckeModule G S A) :
    map g (map f h) = map (g.comp f) h :=
  (rfl)

variable [FiniteStabilizerOrbits G S]

/-- The columns of the coefficient change are the images of the columns. -/
theorem column_map (h : permutationHeckeModule G S A) (s : S) :
    column (map f h) s = (column h s).mapRange f f.map_zero :=
  Finsupp.ext fun t ↦ by simp

/-- The coefficient change is multiplicative for the matrix product. -/
@[simp]
theorem map_mul (h₁ h₂ : permutationHeckeModule G S A) :
    map f (h₁ * h₂) = map f h₁ * map f h₂ := by
  refine Subtype.ext (funext fun p ↦ ?_)
  rw [coe_map, Function.comp_apply, mul_apply, mul_apply,
    map_finsum f ((finite_support_row h₁ p.1).subset fun y hy ↦ left_ne_zero_of_mul hy)]
  exact finsum_congr fun y ↦ _root_.map_mul f _ _

variable [Finite (orbitRel.Quotient G S)]

omit [FiniteStabilizerOrbits G S] in
/-- The coefficient change sends the unit to the unit. -/
@[simp]
theorem map_one : map f (1 : permutationHeckeModule G S A) = 1 := by
  classical
  refine Subtype.ext (funext fun ⟨x, y⟩ ↦ ?_)
  simp [one_apply, Finsupp.single_apply, apply_ite f]

/-- The coefficient change `Fun_G(S × S, A) → Fun_G(S × S, B)` along `f : A →+* B`, as a ring
homomorphism. -/
def mapRingHom : permutationHeckeModule G S A →+* permutationHeckeModule G S B where
  toFun := map f
  map_one' := map_one f
  map_mul' := map_mul f
  map_zero' := (map f).map_zero
  map_add' := (map f).map_add

/-- `mapRingHom f` is `map f`. -/
@[simp]
theorem mapRingHom_apply (h : permutationHeckeModule G S A) : mapRingHom f h = map f h :=
  (rfl)

end PermutationHecke

namespace HeckeAlgebraLevel

variable {G : Type*} [Group G] {U : Subgroup G} {A B : Type*} [CommRing A] [CommRing B]
  [Algebra A B] {V : Type*} [AddCommGroup V] [Module A V] (ρ : Representation A G V)
  [FiniteStabilizerOrbits G (G ⧸ U)]

/-- **The right action commutes with extension of scalars.** If `w` is the `U`-invariant vector
`1 ⊗ v` of the base change `B ⊗[A] V` (for instance
`invariantsBaseChangeMap (ρ.comp U.subtype) (1 ⊗ₜ v)`), then the right action of the coefficient
change of `h ∈ H(G, U; A)` sends `w` to `1 ⊗ (v * h)`. -/
theorem coe_rightAction_map_baseChange (h : HeckeAlgebraLevel G U A)
    (v : invariants (ρ.comp U.subtype)) (w : invariants ((ρ.baseChange B).comp U.subtype))
    (hw : (w : B ⊗[A] V) = 1 ⊗ₜ (v : V)) :
    (rightAction (ρ.baseChange B)
        (MulOpposite.op (PermutationHecke.map (algebraMap A B) h)) w : B ⊗[A] V) =
      1 ⊗ₜ (rightAction ρ (MulOpposite.op h) v : V) := by
  rw [coe_rightAction_apply, coe_rightAction_apply, PermutationHecke.column_map,
    Finsupp.sum_mapRange_index (by simp), hw, Finsupp.sum, Finsupp.sum, tmul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [baseChange_apply, LinearMap.baseChange_tmul, tmul_smul, algebraMap_smul]

/-- **The Hecke-sum comparison under coefficient change.** For an `A`-algebra `B`, a double coset
`D = U g U` and a `U`-invariant `v`, the Hecke sum of `q_{1 ⊗ v}` for the base change
`B ⊗[A] V`, evaluated on `δ_1`, is `1 ⊗ (v * [UgU])`. -/
theorem heckeSum_heckeTestMap_baseChange_single_one (D : HeckeCoset (⊤ : Submonoid G) U U)
    [Finite (DecompQuotient U U (D.out : G)⁻¹)] (v : invariants (ρ.comp U.subtype))
    (w : invariants ((ρ.baseChange B).comp U.subtype))
    (hw : (w : B ⊗[A] V) = 1 ⊗ₜ (v : V)) :
    HeckeCoset.heckeSum D ((leftRegular B G).comp (⊤ : Submonoid G).subtype)
        (Submonoid.mem_top _) le_top (heckeTestMap (ρ.baseChange B) w)
        (MonoidAlgebra.single 1 1) =
      1 ⊗ₜ (rightAction ρ (MulOpposite.op ⟨_, PermutationHecke.indicator_orbit_mem
        (((1 : G) : G ⧸ U), ((D.out : G) : G ⧸ U))⟩) v : V) := by
  rw [heckeSum_heckeTestMap_single_one, ← coe_rightAction_map_baseChange ρ _ v w hw,
    PermutationHecke.map_indicator_orbit]

end HeckeAlgebraLevel

end TauCeti
