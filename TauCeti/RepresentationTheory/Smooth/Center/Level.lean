/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.OfMulAction.Coset.Transfer
public import TauCeti.RepresentationTheory.Smooth.Center.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# The smooth centre as an inverse limit of centres of Hecke algebras

Let `G` be a topological group and `A` a commutative ring. An element `z` of the smooth centre
`Z(G, A)` (`TauCeti.SmoothCenter`) acts on the permutation representation `A[G ⧸ K]` of each open
subgroup `K` by an intertwining map commuting with all intertwining endomorphisms, so by a central
element of the Hecke algebra `End_G(A[G ⧸ K])`, which is `H(G, K; A)` through
`TauCeti.PermutationHecke.toIntertwiningMapAlgEquiv`. This is the `A`-algebra homomorphism
`TauCeti.SmoothCenter.levelCenter K`. For `K' ≤ K` its components are compatible with the
projection `p : A[G ⧸ K'] → A[G ⧸ K]`, and when `[K : K']` is finite and invertible in `A` this
says that the component at `K` is the transition `p ∘ (·) ∘ [K : K']⁻¹ tr` of the component at
`K'` (`Representation.cosetCenterCompress`), where `tr` is the transfer.

Fix a family `𝒦` of compact open subgroups of invertible pro-order in `A`
(`TauCeti.HasUnitProOrder`) such that every open subgroup contains a member of `𝒦`: for instance
all of them when `G` has cofinal invertible pro-order (`TauCeti.HasCofinalUnitProOrder`), or the
open pro-`p` subgroups of a locally pro-`p` group when `p` is invertible in `A`. The compatible
families `(c_K)_{K ∈ 𝒦}` of central elements form the subalgebra
`TauCeti.SmoothCenter.levelCenterLimit 𝒦` of the product, the inverse limit of the centres of the
Hecke algebras along the transitions
(`TauCeti.SmoothCenter.mem_levelCenterLimit_iff_cosetCenterCompress`). The main result is that the
components of `z` identify the smooth centre with this limit
(`TauCeti.SmoothCenter.levelCenterEquiv`),

`Z(G, A) ≃ lim_{K ∈ 𝒦} Z(H(G, K; A))`.

Injectivity is detection of the centre on the generators `A[G ⧸ K]`
(`TauCeti.SmoothCenter.ext_of_ofMulAction_quotient_of_exists_le_stabilizer`). For surjectivity a
compatible family `c` acts on a vector `v` of a smooth representation `V` fixed by `K ∈ 𝒦` through
the intertwining map `φ_v : A[G ⧸ K] → V`, `g K ↦ g v`, as `φ_v (c_K [K])`. Since the transition
along a retraction intertwines every map between levels and not only the projection
(`Representation.cosetCenterCompress_comp`), the family satisfies
`c_K ∘ χ = χ ∘ c_{K'}` for every intertwining map `χ : A[G ⧸ K'] → A[G ⧸ K]` with `K' ≤ K` in `𝒦`
(`TauCeti.SmoothCenter.comp_eq_comp_of_mem_levelCenterLimit`). Applied to the maps
`xK' ↦ xgK`, this makes the elements `c_K [K]` a compatible family of coset elements, so the action
is an element of the smooth centre (`TauCeti.SmoothCenter.ofCosetFamily`).

## Main definitions

* `TauCeti.SmoothCenter.levelCenter K`: the component `Z(G, A) → Z(End_G(A[G ⧸ K]))`.
* `TauCeti.SmoothCenter.levelCenterLimit 𝒦`: the compatible families of central elements of the
  Hecke algebras of the levels in `𝒦`.
* `TauCeti.SmoothCenter.toLevelCenterLimit 𝒦`: the family of components of an element of `Z(G, A)`.
* `TauCeti.SmoothCenter.levelCenterEquiv`: the isomorphism `Z(G, A) ≃ lim_{K ∈ 𝒦} Z(H(G, K; A))`.

## Main results

* `TauCeti.SmoothCenter.cosetCenterCompress_levelCenter`: the components are compatible with the
  transitions.
* `TauCeti.SmoothCenter.mem_levelCenterLimit_iff_cosetCenterCompress`: the limit is taken along the
  transitions.
* `TauCeti.SmoothCenter.toLevelCenterLimit_injective`,
  `TauCeti.SmoothCenter.toLevelCenterLimit_surjective`: the family of components is injective and
  surjective onto the limit.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §1.8, p. 8 and §4.2, p. 19.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Definition I.9.2(i), p. 34.
-/

public section
noncomputable section

open CategoryTheory Representation

universe u v

namespace TauCeti.SmoothCenter

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G]

/-! ### The component at a level -/

/-- The action of `z` on `A[G ⧸ K]` is central in `End_G(A[G ⧸ K])`, by naturality of `z`. -/
private theorem app_mem_center (z : SmoothCenter.{max u v} A G) (K : OpenSubgroup G) :
    (z.app (SmoothRep.of (ofMulAction A G (G ⧸ (K : Subgroup G))))).hom.hom ∈
      Subalgebra.center A (IntertwiningMap (ofMulAction A G (G ⧸ (K : Subgroup G)))
        (ofMulAction A G (G ⧸ (K : Subgroup G)))) :=
  Subalgebra.mem_center_iff.2 fun b ↦ IntertwiningMap.ext <| LinearMap.ext fun x ↦ by
    have := congr($(z.naturality (X := SmoothRep.of (ofMulAction A G (G ⧸ (K : Subgroup G))))
      (Y := SmoothRep.of (ofMulAction A G (G ⧸ (K : Subgroup G))))
      (ObjectProperty.homMk (Rep.ofHom b))).hom.hom x)
    simpa using this.symm

/-- **The component of the smooth centre at a level.** For an open subgroup `K`, an element `z` of
`Z(G, A)` acts on `A[G ⧸ K]` by a central element of the Hecke algebra `End_G(A[G ⧸ K])`; this is an
`A`-algebra homomorphism. -/
def levelCenter (K : OpenSubgroup G) :
    SmoothCenter.{max u v} A G →ₐ[A]
      Subalgebra.center A (IntertwiningMap (ofMulAction A G (G ⧸ (K : Subgroup G)))
        (ofMulAction A G (G ⧸ (K : Subgroup G)))) where
  toFun z := ⟨_, app_mem_center z K⟩
  map_one' := Subtype.ext <| IntertwiningMap.ext <| LinearMap.ext fun _ ↦ by simp
  map_mul' z z' := Subtype.ext <| IntertwiningMap.ext <| LinearMap.ext fun x ↦ by
    simpa using congr(($(CatCenter.mul_app' z z'
      (SmoothRep.of (ofMulAction A G (G ⧸ (K : Subgroup G)))))).hom.hom x)
  map_zero' := Subtype.ext <| IntertwiningMap.ext <| LinearMap.ext fun _ ↦ by simp
  map_add' z z' := Subtype.ext <| IntertwiningMap.ext <| LinearMap.ext fun x ↦ by
    simp [← ObjectProperty.ι_map, Functor.map_add, Rep.add_hom]
  commutes' a := Subtype.ext <| IntertwiningMap.ext <| LinearMap.ext fun x ↦ by
    simpa using algebraMap_app_hom_hom_apply a
      (SmoothRep.of (ofMulAction A G (G ⧸ (K : Subgroup G)))) x

/-- The component of `z` at `K` is its action on `A[G ⧸ K]`. -/
@[simp]
theorem coe_levelCenter (K : OpenSubgroup G) (z : SmoothCenter.{max u v} A G) :
    (levelCenter K z : IntertwiningMap _ _) =
      (z.app (SmoothRep.of (ofMulAction A G (G ⧸ (K : Subgroup G))))).hom.hom :=
  (rfl)

/-- **The component at `K` determines the action on vectors fixed by `K`**: for every intertwining
map `ψ : A[G ⧸ K] → V` into a smooth representation, `z_V ∘ ψ = ψ ∘ z_K`. -/
theorem comp_levelCenter (K : OpenSubgroup G) (z : SmoothCenter.{max u v} A G)
    (V : SmoothRep.{max u v} A G)
    (ψ : IntertwiningMap (ofMulAction A G (G ⧸ (K : Subgroup G))) V.obj.ρ) :
    ψ.comp (levelCenter K z : IntertwiningMap _ _) = (z.app V).hom.hom.comp ψ :=
  IntertwiningMap.ext <| LinearMap.ext fun x ↦ by
    simpa using congr($(z.naturality (X := SmoothRep.of (ofMulAction A G (G ⧸ (K : Subgroup G))))
      (Y := V) (ObjectProperty.homMk (Rep.ofHom ψ))).hom.hom x).symm

/-- **The components are compatible with the transitions**: for `K' ≤ K` with `[K : K']` finite
and invertible in `A`, the transition of the component at `K'` is the component at `K`. -/
@[simp]
theorem cosetCenterCompress_levelCenter {K' K : OpenSubgroup G}
    [Finite ((K : Subgroup G) ⧸ (K' : Subgroup G).subgroupOf K)] (h : (K' : Subgroup G) ≤ K)
    (hu : IsUnit ((K' : Subgroup G).relIndex K : A)) (z : SmoothCenter.{max u v} A G) :
    cosetCenterCompress h hu (levelCenter K' z) = levelCenter K z :=
  (cosetCenterCompress_eq_iff h hu).2
    (comp_levelCenter K' z (SmoothRep.of (ofMulAction A G (G ⧸ (K : Subgroup G))))
      (cosetProjection A h)).symm

/-! ### The inverse limit of the centres -/

omit [SeparatelyContinuousMul G] in
variable (A) in
/-- **The inverse limit of the centres of the Hecke algebras** of the levels in a family `𝒦` of open
subgroups: the families `(c_K)_{K ∈ 𝒦}` of central elements of `End_G(A[G ⧸ K])` compatible with
the projections, `c_K ∘ p = p ∘ c_{K'}` for `K' ≤ K` and `p : A[G ⧸ K'] → A[G ⧸ K]`. When `𝒦`
consists of compact open subgroups of invertible pro-order, these are the families compatible with
the transitions (`TauCeti.SmoothCenter.mem_levelCenterLimit_iff_cosetCenterCompress`). -/
def levelCenterLimit (𝒦 : Set (OpenSubgroup G)) :
    Subalgebra A ((K : 𝒦) → Subalgebra.center A
      (IntertwiningMap (ofMulAction A G (G ⧸ ((K : OpenSubgroup G) : Subgroup G)))
        (ofMulAction A G (G ⧸ ((K : OpenSubgroup G) : Subgroup G))))) where
  carrier := {c | ∀ (K K' : 𝒦) (h : ((K' : OpenSubgroup G) : Subgroup G) ≤ K),
    (c K : IntertwiningMap _ _).comp (cosetProjection A h) =
      (cosetProjection A h).comp (c K' : IntertwiningMap _ _)}
  mul_mem' {c d} hc hd K K' h := IntertwiningMap.ext <| LinearMap.ext fun x ↦ by
    have hd' := congr($(hd K K' h) x)
    have hc' := congr($(hc K K' h) ((d K').val x))
    simp only [IntertwiningMap.comp_apply] at hd' hc'
    simp [hd', hc']
  add_mem' {c d} hc hd K K' h := IntertwiningMap.ext <| LinearMap.ext fun x ↦ by
    simpa using congr($(hc K K' h) x + $(hd K K' h) x)
  algebraMap_mem' a K K' h := IntertwiningMap.ext <| LinearMap.ext fun x ↦ by simp

omit [SeparatelyContinuousMul G] in
/-- Defining characterization of `levelCenterLimit`. -/
theorem mem_levelCenterLimit_iff {𝒦 : Set (OpenSubgroup G)}
    {c : (K : 𝒦) → Subalgebra.center A
      (IntertwiningMap (ofMulAction A G (G ⧸ ((K : OpenSubgroup G) : Subgroup G)))
        (ofMulAction A G (G ⧸ ((K : OpenSubgroup G) : Subgroup G))))} :
    c ∈ levelCenterLimit A 𝒦 ↔ ∀ (K K' : 𝒦) (h : ((K' : OpenSubgroup G) : Subgroup G) ≤ K),
      (c K : IntertwiningMap _ _).comp (cosetProjection A h) =
        (cosetProjection A h).comp (c K' : IntertwiningMap _ _) :=
  Iff.rfl

/-- For `K' ≤ K` in a family `𝒦` of compact open subgroups of invertible pro-order, `[K : K']` is
finite and invertible in `A`. -/
private theorem isFiniteRelIndex_and_isUnit_relIndex {𝒦 : Set (OpenSubgroup G)}
    (h𝒦 : ∀ K ∈ 𝒦, IsCompact (K : Set G) ∧ HasUnitProOrder A K) (K K' : 𝒦) :
    ((K' : OpenSubgroup G) : Subgroup G).IsFiniteRelIndex K ∧
      IsUnit (((K' : OpenSubgroup G) : Subgroup G).relIndex K : A) :=
  ⟨Subgroup.isFiniteRelIndex_of_isOpen_of_isCompact (K' : OpenSubgroup G).isOpen
    (h𝒦 K K.property).left,
    (h𝒦 K K.property).right.isUnit_relIndex_openSubgroup (h𝒦 K K.property).left K'⟩

/-- **The limit is taken along the transitions**: when `𝒦` consists of compact open subgroups of
invertible pro-order, a family lies in `levelCenterLimit A 𝒦` if and only if its component at `K`
is the transition of its component at `K'` for all `K' ≤ K` in `𝒦`. -/
theorem mem_levelCenterLimit_iff_cosetCenterCompress {𝒦 : Set (OpenSubgroup G)}
    (h𝒦 : ∀ K ∈ 𝒦, IsCompact (K : Set G) ∧ HasUnitProOrder A K)
    {c : (K : 𝒦) → Subalgebra.center A
      (IntertwiningMap (ofMulAction A G (G ⧸ ((K : OpenSubgroup G) : Subgroup G)))
        (ofMulAction A G (G ⧸ ((K : OpenSubgroup G) : Subgroup G))))} :
    c ∈ levelCenterLimit A 𝒦 ↔ ∀ (K K' : 𝒦) (h : ((K' : OpenSubgroup G) : Subgroup G) ≤ K)
      (hu : IsUnit (((K' : OpenSubgroup G) : Subgroup G).relIndex K : A))
      [Finite (((K : OpenSubgroup G) : Subgroup G) ⧸
        ((K' : OpenSubgroup G) : Subgroup G).subgroupOf K)],
      cosetCenterCompress h hu (c K') = c K := by
  refine ⟨fun hc K K' h hu _ ↦ (cosetCenterCompress_eq_iff h hu).2 (hc K K' h), fun hc K K' h ↦ ?_⟩
  obtain ⟨_, hu⟩ := isFiniteRelIndex_and_isUnit_relIndex h𝒦 K K'
  exact (cosetCenterCompress_eq_iff h _).1 (hc K K' h hu)

/-- **A compatible family is intertwined by every map between levels**: for `K' ≤ K` in a family `𝒦`
of compact open subgroups of invertible pro-order, `c_K ∘ χ = χ ∘ c_{K'}` for every intertwining map
`χ : A[G ⧸ K'] → A[G ⧸ K]`, not only the projection. -/
theorem comp_eq_comp_of_mem_levelCenterLimit {𝒦 : Set (OpenSubgroup G)}
    (h𝒦 : ∀ K ∈ 𝒦, IsCompact (K : Set G) ∧ HasUnitProOrder A K)
    {c : (K : 𝒦) → Subalgebra.center A
      (IntertwiningMap (ofMulAction A G (G ⧸ ((K : OpenSubgroup G) : Subgroup G)))
        (ofMulAction A G (G ⧸ ((K : OpenSubgroup G) : Subgroup G))))}
    (hc : c ∈ levelCenterLimit A 𝒦) {K K' : 𝒦} (h : ((K' : OpenSubgroup G) : Subgroup G) ≤ K)
    (χ : IntertwiningMap (ofMulAction A G (G ⧸ ((K' : OpenSubgroup G) : Subgroup G)))
      (ofMulAction A G (G ⧸ ((K : OpenSubgroup G) : Subgroup G)))) :
    (c K : IntertwiningMap _ _).comp χ = χ.comp (c K' : IntertwiningMap _ _) := by
  obtain ⟨_, hu⟩ := isFiniteRelIndex_and_isUnit_relIndex h𝒦 K K'
  rw [← (mem_levelCenterLimit_iff_cosetCenterCompress h𝒦).1 hc K K' h hu]
  exact cosetCenterCompress_comp h hu (c K') χ

variable (A) in
/-- The family of components of an element of the smooth centre at the levels in `𝒦`, a compatible
family. -/
def toLevelCenterLimit (𝒦 : Set (OpenSubgroup G)) :
    SmoothCenter.{max u v} A G →ₐ[A] levelCenterLimit A 𝒦 :=
  (AlgHom.pi fun K : 𝒦 ↦ levelCenter (K : OpenSubgroup G)).codRestrict _ fun z K _ h ↦
    (comp_levelCenter _ z (SmoothRep.of (ofMulAction A G (G ⧸ ((K : OpenSubgroup G) : Subgroup G))))
      (cosetProjection A h)).symm

/-- The component at `K` of the family of components of `z` is the component of `z` at `K`. -/
@[simp]
theorem coe_toLevelCenterLimit_apply (𝒦 : Set (OpenSubgroup G)) (z : SmoothCenter.{max u v} A G)
    (K : 𝒦) :
    (toLevelCenterLimit A 𝒦 z).val K = levelCenter (K : OpenSubgroup G) z :=
  (rfl)

variable {𝒦 : Set (OpenSubgroup G)} (hcof : ∀ U : OpenSubgroup G, ∃ K ∈ 𝒦, K ≤ U)
include hcof

/-- **The components at the levels in `𝒦` determine an element of the smooth centre**, when every
open subgroup contains a member of `𝒦`. -/
theorem toLevelCenterLimit_injective :
    Function.Injective (toLevelCenterLimit.{u, v} A 𝒦) := fun z z' hzz' ↦
  ext_of_ofMulAction_quotient_of_exists_le_stabilizer (· ∈ 𝒦)
    (fun V v ↦ (hcof ⟨_, IsSmooth.isOpen_stabilizer v⟩).imp fun _ hK ↦ hK)
    fun K hK ↦ ObjectProperty.hom_ext _ <| Rep.hom_ext <| by
      simpa using congr_arg (fun c : levelCenterLimit A 𝒦 ↦ (c.val ⟨K, hK⟩).val) hzz'

/-! ### Surjectivity: the action of a compatible family -/

variable (h𝒦 : ∀ K ∈ 𝒦, IsCompact (K : Set G) ∧ HasUnitProOrder A K)
include h𝒦

omit hcof in
/-- **The images of the cosets under a compatible family are compatible**: for `K' ≤ K` in `𝒦` and
`g ∈ G` such that `K'` fixes the coset `gK`, the map `A[G ⧸ K'] → A[G ⧸ K]`, `xK' ↦ xgK`, sends
`c_{K'} [K']` to `g c_K [K]`. -/
private theorem cosetLift_levelCenterLimit (c : levelCenterLimit A 𝒦) {K K' : OpenSubgroup G}
    (hK : K ∈ 𝒦) (hK' : K' ∈ 𝒦) (h : K' ≤ K) (g : G)
    (hg : (K' : Subgroup G) ≤ (ofMulAction A G (G ⧸ (K : Subgroup G))).stabilizer
      (MonoidAlgebra.single (g : G ⧸ (K : Subgroup G)) 1)) :
    (ofMulAction A G (G ⧸ (K : Subgroup G))).cosetLift _ _ hg ((c.val ⟨K', hK'⟩).val
      (MonoidAlgebra.single ((1 : G) : G ⧸ (K' : Subgroup G)) 1)) =
      ofMulAction A G (G ⧸ (K : Subgroup G)) g ((c.val ⟨K, hK⟩).val
        (MonoidAlgebra.single ((1 : G) : G ⧸ (K : Subgroup G)) 1)) := by
  have := congr($(comp_eq_comp_of_mem_levelCenterLimit h𝒦 c.property (K := ⟨K, hK⟩)
    (K' := ⟨K', hK'⟩) h ((ofMulAction A G (G ⧸ (K : Subgroup G))).cosetLift _ _ hg))
    (MonoidAlgebra.single ((1 : G) : G ⧸ (K' : Subgroup G)) 1))
  -- The coset `g K` is the translate by `g` of the coset `K`.
  have hgK : MonoidAlgebra.single (g : G ⧸ (K : Subgroup G)) (1 : A) =
      ofMulAction A G (G ⧸ (K : Subgroup G)) g
        (MonoidAlgebra.single ((1 : G) : G ⧸ (K : Subgroup G)) 1) := by
    simp [ofMulAction_single]
  simp only [IntertwiningMap.comp_apply, cosetLift_single, map_one, one_apply_eq_self,
    one_smul] at this
  rw [← this, hgK, IntertwiningMap.isIntertwining]

/-- A compatible family, acting on every smooth representation, as an element of the smooth
centre: on a vector `v` fixed by `K ∈ 𝒦` it acts as `φ_v (c_K [K])`. -/
private def ofLimit (c : levelCenterLimit A 𝒦) : SmoothCenter.{max u v} A G :=
  ofCosetFamily hcof
    (fun K hK ↦ (c.val ⟨K, hK⟩).val (MonoidAlgebra.single ((1 : G) : G ⧸ (K : Subgroup G)) 1))
    fun _ hK _ hK' h g hg ↦ cosetLift_levelCenterLimit h𝒦 c hK hK' h g hg

/-- The component at `K ∈ 𝒦` of the element of the smooth centre given by a compatible family `c`
is `c_K`. -/
private theorem levelCenter_ofLimit (c : levelCenterLimit A 𝒦) (K : 𝒦) :
    levelCenter (K : OpenSubgroup G) (ofLimit hcof h𝒦 c) = c.val K :=
  Subtype.ext <| by
    ext1
    rw [coe_levelCenter, ofLimit, ofCosetFamily_app_apply _ _ _ _ K.property
      (le_stabilizer_ofMulAction_single_one A _)]
    exact congr($((IntertwiningMap.id _).eq_cosetLift.symm) _)

/-- **Every compatible family comes from the smooth centre**, when `𝒦` consists of compact open
subgroups of invertible pro-order and every open subgroup contains a member of `𝒦`. -/
theorem toLevelCenterLimit_surjective :
    Function.Surjective (toLevelCenterLimit.{u, v} A 𝒦) := fun c ↦
  ⟨ofLimit hcof h𝒦 c, Subtype.ext <| funext fun K ↦ levelCenter_ofLimit hcof h𝒦 c K⟩

/-- **The smooth centre is the inverse limit of the centres of the Hecke algebras.** Let `𝒦` be a
family of compact open subgroups of invertible pro-order in `A` such that every open subgroup
contains a member of `𝒦`. Taking components at the levels in `𝒦` identifies `Z(G, A)` with the
compatible families of central elements of the Hecke algebras `End_G(A[G ⧸ K])`, `K ∈ 𝒦`:
`Z(G, A) ≃ lim_{K ∈ 𝒦} Z(H(G, K; A))`. -/
def levelCenterEquiv : SmoothCenter.{max u v} A G ≃ₐ[A] levelCenterLimit A 𝒦 :=
  AlgEquiv.ofBijective (toLevelCenterLimit A 𝒦)
    ⟨toLevelCenterLimit_injective hcof, toLevelCenterLimit_surjective hcof h𝒦⟩

/-- `levelCenterEquiv` sends `z` to its family of components. -/
@[simp]
theorem levelCenterEquiv_apply (z : SmoothCenter.{max u v} A G) :
    levelCenterEquiv hcof h𝒦 z = toLevelCenterLimit A 𝒦 z :=
  (rfl)

/-- The element of the smooth centre corresponding to a compatible family `c` acts on `A[G ⧸ K]`,
for `K ∈ 𝒦`, by `c_K`. -/
@[simp]
theorem levelCenter_levelCenterEquiv_symm (c : levelCenterLimit A 𝒦) (K : 𝒦) :
    levelCenter (K : OpenSubgroup G) ((levelCenterEquiv hcof h𝒦).symm c) = c.val K := by
  have := congr_arg (fun d : levelCenterLimit A 𝒦 ↦ d.val K)
    ((levelCenterEquiv hcof h𝒦).apply_symm_apply c)
  rwa [levelCenterEquiv_apply, coe_toLevelCenterLimit_apply] at this

end TauCeti.SmoothCenter
