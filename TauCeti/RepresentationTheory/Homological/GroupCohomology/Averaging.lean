/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.CategoryTheory.Linear.Endomorphism
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Contraction
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.RepresentationTheory.Invariants

/-!
# The averaging contraction of the inhomogeneous cochains of a finite group

Let `G` be a finite group and `A` a representation of `G` over a commutative ring `k`. Suppose
multiplication by `|G|` is bijective on `A`, expressed by `IsIso (Fintype.card G • 𝟙 A)` in
`Rep k G` (`ConcreteCategory.isIso_iff_bijective`). Division by `|G|` below is the inverse of
this morphism; `|G|` need not be a unit of `k`. For instance, for `C₂` acting by negation on
`ℤ/9` over `ℤ`, division by two is multiplication by five.

Averaging an `(n + 1)`-cochain over its last argument,
$$(hf)(g_1, \dots, g_n) = \frac{1}{|G|} \sum_{g \in G} f(g_1, \dots, g_n, g),$$
is a contracting homotopy of the complex of inhomogeneous cochains `inhomogeneousCochains A`
in positive degrees, in Mathlib's convention for the differential
`inhomogeneousCochains.d`, whose first face is `g_0 • f(g_1, …, g_n)`.

Precisely, with the sign `(-1)^(n+1)` on the component of degree `n + 1 → n`, the identity of
`inhomogeneousCochains A` is homotopic to the projection onto the invariants placed in degree `0`.
Its degree-zero component is `Representation.norm` followed by division by `|G|` on `A`. When
`|G|` is invertible in `k`, this is Mathlib's `Representation.averageMap`.
In particular every positive-degree cocycle has an explicit primitive, `(-1)^(n+1)` times its
average over the last argument. Both are assembled from the two identities of the average with
the differential by `TauCeti.groupCohomology.homotopyOfDCompEq` and
`TauCeti.inhomogeneousCochains.d_smul_of_d_comp_eq`. The vanishing of positive-degree cohomology
that this implies is `groupCohomology.subsingleton_of_bijective_nsmul`, proved there by
corestriction. The chain-level contraction, rather than the vanishing alone, is what a comparison
of cochain complexes built from finite-group actions with their invariants uses.

The last argument is used because the last face of the differential, `f(g_0, …, g_{n-1})`, does
not involve the action, while the translation `g ↦ g_n g` absorbs the face that multiplies `g_n`
into the averaged variable.

## Main declarations

* `TauCeti.inhomogeneousCochains.averageLast`: the average of an `(n + 1)`-cochain over its last
  argument.
* `TauCeti.inhomogeneousCochains.d_comp_averageLast`: `h ∘ d = d ∘ h + (-1)^n` on
  `(n + 1)`-cochains.
* `TauCeti.inhomogeneousCochains.d_zero_comp_averageLast`: `h ∘ d = |G|⁻¹ N - 1` on
  `0`-cochains.
* `TauCeti.inhomogeneousCochains.d_smul_averageLast_of_d_eq_zero`: the explicit primitive of a
  positive-degree cocycle.
* `TauCeti.groupCohomology.averageCochainMap`: the averaging projection in degree `0`, as an
  endomorphism of `inhomogeneousCochains A`.
* `TauCeti.groupCohomology.isProj_averageCochainMap_f_zero`: the degree-zero component projects
  onto the kernel of the first differential.
* `TauCeti.groupCohomology.averageCochainMap_f_zero_of_invertible`: comparison with
  `Representation.averageMap` when `|G|` is invertible in `k`.
* `TauCeti.groupCohomology.averagingHomotopy`: the homotopy from the identity of
  `inhomogeneousCochains A` to `TauCeti.groupCohomology.averageCochainMap A`.

## References

* K. S. Brown, *Cohomology of groups*, Graduate Texts in Mathematics 87, Springer, 1982,
  Chapter III, Sections 9 and 10, for the vanishing of positive-degree cohomology of a finite
  group whose order is invertible on the coefficients.
-/

public section

noncomputable section

universe u

open CategoryTheory

namespace TauCeti.inhomogeneousCochains

open _root_.inhomogeneousCochains

section

variable {k G : Type*} [Ring k] [Monoid G] [Fintype G] (A : Rep k G)
  [IsIso (Fintype.card G • 𝟙 A)]

/-- Average an `(n + 1)`-cochain over its last argument, dividing the sum by `|G|` in `A`. -/
def averageLast (n : ℕ) :
    ModuleCat.of k ((Fin (n + 1) → G) → A) ⟶ ModuleCat.of k ((Fin n → G) → A) :=
  ModuleCat.ofHom
  { toFun f x := (inv (Fintype.card G • 𝟙 A)).hom (∑ g : G, f (Fin.snoc x g))
    map_add' f f' := by
      ext
      simp only [Pi.add_apply, Finset.sum_add_distrib, map_add]
    map_smul' r f := by
      ext
      simp only [Pi.smul_apply, RingHom.id_apply, ← Finset.smul_sum, map_smul] }

/-- The value of the average over the last argument. -/
@[simp]
theorem averageLast_hom_apply (n : ℕ) (f : (Fin (n + 1) → G) → A) (x : Fin n → G) :
    (averageLast A n).hom f x =
      (inv (Fintype.card G • 𝟙 A)).hom (∑ g : G, f (Fin.snoc x g)) :=
  (rfl)

end

variable {k G : Type u} [CommRing k] [Group G] [Fintype G] (A : Rep k G)
  [IsIso (Fintype.card G • 𝟙 A)]

/-- **Averaging over the last argument is a homotopy relation with the differential.** On
`(n + 1)`-cochains, `h ∘ d = d ∘ h + (-1)^n`. -/
theorem d_comp_averageLast (n : ℕ) :
    d A (n + 1) ≫ averageLast A (n + 1) = averageLast A n ≫ d A n + (-1 : k) ^ n • 𝟙 _ := by
  ext f y
  -- Evaluate both sides at `f` and `y`: the right side becomes
  -- `ρ(y_0) (h f (tail y)) + ∑ j, (-1)^(j+1) • h f (contractNth j y) + (-1)^n • f y`.
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_add, ModuleCat.hom_smul,
    LinearMap.add_apply, LinearMap.smul_apply, ModuleCat.hom_id, LinearMap.id_apply, d_hom_apply,
    Pi.add_apply, Pi.smul_apply]
  -- Unfold `h` and split the last two faces of `d f` evaluated at `Fin.snoc y g`. The other
  -- contractions commute with appending `g`; contracting the last two entries gives
  -- `f (Fin.snoc (init y) (y_n * g))`; the last face drops `g` and gives `f y`.
  simp only [averageLast, ModuleCat.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk, d_hom_apply,
    Fin.snoc_apply_zero, Fin.sum_univ_castSucc (n := n + 1),
    Fin.sum_univ_castSucc (n := n), Fin.contractNth_castSucc_castSucc_snoc,
    Fin.contractNth_castSucc_last_snoc, Fin.contractNth_last, Fin.init_snoc]
  -- The differential drops the first argument as `fun i => _ i.succ`, which is `Fin.tail`.
  have htail (g : G) : (fun i => (Fin.snoc y g : Fin (n + 2) → G) i.succ) =
      Fin.snoc (fun i => y i.succ) g :=
    Fin.tail_snoc y g
  have hlast : ∑ g, f (Fin.snoc (Fin.init y) (y (Fin.last n) * g)) =
      ∑ g, f (Fin.snoc (Fin.init y) g) :=
    Equiv.sum_comp (Equiv.mulLeft (y (Fin.last n))) fun g => f (Fin.snoc (Fin.init y) g)
  -- Translation absorbs `y_n` into the averaged variable. The constant last face sums to
  -- `|G| • f y`, and division in `Rep k G` commutes with the action in the first face.
  simp only [htail, Finset.sum_add_distrib, ← Finset.smul_sum, hlast, Finset.sum_comm (γ := G),
    Fin.val_castSucc, Fin.val_last]
  rw [Finset.sum_const, Finset.card_univ]
  have hc : (inv (Fintype.card G • 𝟙 A)).hom (Fintype.card G • f y) = f y :=
    Rep.inv_hom_apply _ _ (asIso (Fintype.card G • 𝟙 A)) (f y)
  have hsign : (-1 : k) ^ (n + 1 + 1) = (-1) ^ n := by ring
  simp only [map_add, map_smul, map_sum, Rep.hom_comm_apply, hc, hsign, ← add_assoc]

/-- **Averaging over the last argument of a coboundary of degree one.** On `0`-cochains,
`h ∘ d` is the averaging projection minus the identity. -/
theorem d_zero_comp_averageLast :
    d A 0 ≫ averageLast A 0 =
      ModuleCat.ofHom (((inv (Fintype.card G • 𝟙 A)).hom.toLinearMap ∘ₗ A.ρ.norm).compLeft
        (Fin 0 → G)) - 𝟙 _ := by
  refine ModuleCat.hom_ext (LinearMap.ext fun f => funext fun y => ?_)
  have hy (z : Fin 0 → G) : z = y := Subsingleton.elim z y
  have hsum : ∑ g : G, (d A 0).hom f (Fin.snoc y g) =
      A.ρ.norm (f y) - Fintype.card G • f y := by
    simp [d_hom_apply, hy, Fin.snoc_zero, ← sub_eq_add_neg, Finset.sum_sub_distrib,
      Representation.norm]
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, averageLast_hom_apply, hsum, map_sub]
  exact congrArg ((inv (Fintype.card G • 𝟙 A)).hom (A.ρ.norm (f y)) - ·)
    (Rep.inv_hom_apply _ _ (asIso (Fintype.card G • 𝟙 A)) (f y))

/-- **The explicit primitive of a positive-degree cocycle.** An `(n + 1)`-cocycle `f` is the
coboundary of `(-1)^(n+1)` times its average over the last argument. -/
theorem d_smul_averageLast_of_d_eq_zero {n : ℕ} {f : ModuleCat.of k ((Fin (n + 1) → G) → A)}
    (hf : (d A (n + 1)).hom f = 0) :
    (d A n).hom ((-1 : k) ^ (n + 1) • (averageLast A n).hom f) = f :=
  d_smul_of_d_comp_eq (d_comp_averageLast A n) hf

end TauCeti.inhomogeneousCochains

namespace TauCeti.groupCohomology

open _root_.groupCohomology _root_.inhomogeneousCochains TauCeti.inhomogeneousCochains

variable {k G : Type u} [CommRing k] [Group G] [Fintype G] (A : Rep.{u} k G)

section

variable [IsIso (Fintype.card G • 𝟙 A)]

/-- The averaging projection onto the invariants placed in degree `0`, as an endomorphism of the
complex of inhomogeneous cochains: the normalized norm on `0`-cochains and zero in positive
degrees. -/
def averageCochainMap : inhomogeneousCochains A ⟶ inhomogeneousCochains A :=
  CochainComplex.ofDegreeZero _ _
    (comp_d_zero_eq_zero (d_comp_averageLast A) (d_zero_comp_averageLast A))

/-- In degree `0`, the cochain map divides the norm by `|G|` on the coefficients. -/
@[simp]
theorem averageCochainMap_f_zero :
    (averageCochainMap A).f 0 =
      ModuleCat.ofHom (((inv (Fintype.card G • 𝟙 A)).hom.toLinearMap ∘ₗ A.ρ.norm).compLeft
        (Fin 0 → G)) :=
  CochainComplex.ofDegreeZero_f_zero _

/-- In positive degrees, `TauCeti.groupCohomology.averageCochainMap` is zero. -/
@[simp]
theorem averageCochainMap_f_succ (n : ℕ) : (averageCochainMap A).f (n + 1) = 0 :=
  CochainComplex.ofDegreeZero_f_succ _ n

/-- The degree-zero component projects onto the `0`-cocycles, i.e. the invariant vectors. -/
theorem isProj_averageCochainMap_f_zero :
    LinearMap.IsProj (LinearMap.ker (d A 0).hom) ((averageCochainMap A).f 0).hom where
  map_mem f := by
    have h := (averageCochainMap A).comm 0 1
    rw [inhomogeneousCochains.d_def, averageCochainMap_f_succ A 0, Limits.comp_zero] at h
    simpa using congr($(h).hom f)
  map_id f hf := by
    have h := congr($(d_zero_comp_averageLast A).hom f)
    simpa [LinearMap.mem_ker.mp hf, sub_eq_zero] using h.symm

/-- **The averaging contraction.** The identity of the complex of inhomogeneous cochains is
homotopic to the averaging projection onto the invariants placed in degree `0`, through the
homotopy whose component from degree `n + 1` to degree `n` is `(-1)^(n+1)` times the average
over the last argument (`TauCeti.groupCohomology.averagingHomotopy_hom_succ`). -/
def averagingHomotopy : Homotopy (𝟙 (inhomogeneousCochains A)) (averageCochainMap A) :=
  homotopyOfDCompEq (d_comp_averageLast A) (d_zero_comp_averageLast A)

/-- The component of `TauCeti.groupCohomology.averagingHomotopy` from degree `n + 1` to degree
`n` is `(-1)^(n+1)` times the average over the last argument. -/
@[simp]
theorem averagingHomotopy_hom_succ (n : ℕ) :
    (averagingHomotopy A).hom (n + 1) n = (-1 : k) ^ (n + 1) • averageLast A n :=
  homotopyOfDCompEq_hom_succ (d_comp_averageLast A) (d_zero_comp_averageLast A) n

end

/-- When the group order is invertible in `k`, the degree-zero projection is Mathlib's
`Representation.averageMap`. -/
theorem averageCochainMap_f_zero_of_invertible [Invertible (Fintype.card G : k)] :
    let _ : IsIso (Fintype.card G • 𝟙 A) :=
      Linear.isIso_nsmul_id (isUnit_of_invertible (Fintype.card G : k))
    (averageCochainMap A).f 0 = ModuleCat.ofHom (A.ρ.averageMap.compLeft (Fin 0 → G)) := by
  intro _
  have hinv : inv (Fintype.card G • 𝟙 A) = ⅟(Fintype.card G : k) • 𝟙 A := by
    apply IsIso.inv_eq_of_hom_inv_id
    rw [← Nat.cast_smul_eq_nsmul k, Linear.smul_comp, Category.id_comp, smul_smul,
      mul_invOf_self, one_smul]
  rw [averageCochainMap_f_zero, A.ρ.averageMap_eq_invOf_card_smul_norm]
  simp [hinv, Rep.smul_hom, LinearMap.smul_comp]

end TauCeti.groupCohomology
