/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.WeilGroup.Topology
public import TauCeti.RepresentationTheory.Langlands.LHom.Basic
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import TauCeti.FieldTheory.WeilGroup.ProfiniteCompletion
import TauCeti.GroupTheory.CrossedCocycle.DenseExtension
import TauCeti.RepresentationTheory.Langlands.LHom.Profinite
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact
import TauCeti.Topology.Algebra.PointTopology.NoSmallSubgroups

/-!
# L-homomorphisms over the Weil group of a function field

Let `F` be a function field over a finite field `k`, let `W` be its Weil group and let `Γ` be its
Galois group for a separable closure. More generally `F` can be any field over `k`, with a normal
extension in place of the separable closure. Let `W` act on two affine groups `G₁` and `G₂` over a
topological ring `E`, and let `(f, a)` be an L-homomorphism from `G₁(E) ⋊ W` to `G₂(E) ⋊ W`. This
file is about its continuous crossed cocycle `a : W → G₂(E)`. For trivial `G₁` the L-homomorphisms
are the continuous crossed cocycles (`TauCeti.Langlands.LHom.equivCocycle`), that is, the Langlands
parameters of `G₂`, without a condition on the ramification.

Let first `E` be `ℂ`, let `G₂` be of finite type and let `W` act on it through a finite quotient.
Then `a` takes finitely many values on the geometric subgroup of `W`, the kernel of the degree, and
it is trivial on the elements of this subgroup that fix a suitable finite extension of `F`. For
`ℓ`-adic coefficients this is false. For example the `ℓ`-adic cyclotomic character of `W` and a
Kummer cocycle define a continuous homomorphism from `W` to `GL₂(ℚ_ℓ)` that is in general infinite
on the geometric subgroup.

Now let the action of `W` come from an action of `Γ` with open kernel. An L-homomorphism over `W` is
inflated from `Γ` if and only if

* the cocycle `a` takes finitely many values, for complex coefficients;
* the values of `a` lie in a compact set, for totally disconnected coefficients such as an algebraic
  closure of `ℚ_ℓ`.

For this `F` has finitely many constants, and its extension contains a separable closure of `k`. In
the second case the coordinate ring of `G₁` is also projective over `E`, for example `E` a field.
The unramified character `w ↦ z ^ deg w` shows the difference between the two cases. It is the
restriction of a continuous character of `Γ` if and only if `z` is a root of unity, for complex `z`,
and if and only if `z` is a unit of the ring of integers, for `ℓ`-adic `z`.

## Main results

* `TauCeti.Langlands.LHom.finite_image_cocycle_ker_degree`: a complex cocycle takes finitely many
  values on the geometric subgroup.
* `TauCeti.Langlands.LHom.exists_intermediateField_forall_cocycle_eq_one`: it is trivial on the
  geometric subgroup of a finite extension.
* `TauCeti.Langlands.LHom.exists_comap_continuousToGal_eq_iff_finite` and
  `TauCeti.Langlands.LHom.exists_comap_continuousToGal_eq_iff_isCompact`: the criteria for an
  L-homomorphism over the Weil group to come from the Galois group.

## References

* A. Borel, *Automorphic L-functions*, §§8 and 15.1.
* J. Tate, *Number theoretic background*, in *Automorphic forms, representations and
  L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §§1 and 4.
-/

public section

open CategoryTheory SemidirectProduct Topology WithConv TauCeti.CommHopfAlgCat

namespace TauCeti.Langlands.LHom

universe u

variable {k F L : Type*} [Field k] [Fintype k] [Field F] [Field L] [Algebra F L] [Algebra k L]
  [Normal F L]

/-! ### Complex coefficients on the geometric subgroup -/

section Complex

variable [Infinite (algebraicClosure k L)] {E : Type u} [NormedCommRing E] [NormSMulClass ℤ E]
  {A B : _root_.CommHopfAlgCat.{u} E} [Algebra.FiniteType E B] {σ : WeilGroup k F L →* Aut A}
  {τ : WeilGroup k F L →* Aut B} [Finite τ.range]

/-- **A complex cocycle takes finitely many values on the geometric subgroup** of the Weil group,
which is the kernel of the degree. Here the target is of finite type and the Weil group acts on it
through a finite quotient. -/
theorem finite_image_cocycle_ker_degree (φ : LHom σ τ) :
    (φ.cocycle '' (WeilGroup.degree k F L).ker).Finite := by
  have := isCompact_iff_compactSpace.1 (WeilGroup.isCompact_ker_degree k F L)
  rw [← Set.range_domRestrict]
  exact (φ.isLocallyConstant_cocycle.comp_continuous continuous_subtypeVal).range_finite

/-- **A complex cocycle is trivial on the geometric subgroup of a finite extension.** Let the target
be of finite type and let the Weil group act on it through a finite quotient. Then there is a finite
normal extension `M` of `F` in `L` such that the cocycle of a complex L-homomorphism is trivial on
all `w` of degree `0` that fix `M`. -/
theorem exists_intermediateField_forall_cocycle_eq_one (φ : LHom σ τ) :
    ∃ M : IntermediateField F L, FiniteDimensional F M ∧ Normal F M ∧
      ∀ w, WeilGroup.degree k F L w = 1 → WeilGroup.toGal k F L w ∈ M.fixingSubgroup →
        φ.cocycle w = 1 := by
  have h : {w | φ.cocycle w = 1} ∈ 𝓝 (1 : WeilGroup k F L) :=
    (φ.isLocallyConstant_cocycle.isOpen_fiber 1).mem_nhds φ.cocycle.apply_one
  have h' := (WeilGroup.isOpenEmbedding_ofGeometric k F L).continuous.continuousAt.preimage_mem_nhds
    ((map_one (WeilGroup.ofGeometric k F L)).symm ▸ h)
  rw [nhds_subtype_eq_comap] at h'
  obtain ⟨V, hV, hVφ⟩ := h'
  obtain ⟨M, hM, hMn, hMV⟩ := (krullTopology_mem_nhds_one_iff_of_normal F L V).1 hV
  refine ⟨M, hM, hMn, fun w hw hwM ↦ ?_⟩
  obtain ⟨g, rfl⟩ : w ∈ (WeilGroup.ofGeometric k F L).range := by
    rwa [WeilGroup.range_ofGeometric, MonoidHom.mem_ker]
  exact hVφ (hMV (by simpa using hwM))

end Complex

/-! ### L-homomorphisms that come from the Galois group -/

section Inflation

variable [IsSepClosed (algebraicClosure k L)] [Algebra k F] [IsScalarTower k F L]
  [FiniteDimensional k (algebraicClosure k F)]

omit [IsSepClosed (algebraicClosure k L)] in
/-- The cocycle of an L-homomorphism over the Weil group, as a cocycle for the restriction of the
action of `Gal(L/F)` on points. The L-homomorphism comes from `Gal(L/F)` if and only if this cocycle
does, if the compatibility with a homomorphism of affine groups is a closed condition on
`Gal(L/F)`. -/
private theorem exists_crossedCocycle_exists_comap_continuousToGal_eq_iff
    [Infinite (algebraicClosure k L)] {E : Type u} [CommRing E] [TopologicalSpace E]
    {A B : _root_.CommHopfAlgCat.{u} E} {σ : Gal(L/F) →* Aut A} {τ : Gal(L/F) →* Aut B}
    (hσ : IsOpen (σ.ker : Set Gal(L/F))) (hτ : IsOpen (τ.ker : Set Gal(L/F)))
    (hcl : ∀ c : CrossedCocycle (pointsAction τ E), Continuous c → ∀ f f' : B ⟶ A,
      IsClosed {g | c g • f = f'})
    (φ : LHom (σ.comp (WeilGroup.continuousToGal k F L : WeilGroup k F L →* Gal(L/F)))
      (τ.comp (WeilGroup.continuousToGal k F L : WeilGroup k F L →* Gal(L/F)))) :
    ∃ a : CrossedCocycle ((pointsAction τ E).comp (WeilGroup.toGal k F L)), ⇑a = φ.cocycle ∧
      ((∃ ψ : LHom σ τ, ψ.comap (WeilGroup.continuousToGal k F L) = φ) ↔
        ∃ c : CrossedCocycle (pointsAction τ E), Continuous c ∧
          c.comap (WeilGroup.toGal k F L) = a) := by
  let a := φ.cocycle.comapOfEq (.id _) (β := (pointsAction τ E).comp (WeilGroup.toGal k F L))
    (by simp [pointsAction_comp])
  have ha : ⇑a = φ.cocycle := funext fun w ↦ by simp [a]
  refine ⟨a, ha, ?_⟩
  rw [exists_comap_eq_iff_of_isClosed hσ hτ (by simpa using WeilGroup.denseRange_toGal k F L) hcl]
  simp [CrossedCocycle.ext_iff, ha]

/-- **Inflated complex L-homomorphisms.** Let `Gal(L/F)` act on the source and on the target with
open kernels, and let the target be of finite type. An L-homomorphism over the Weil group with
complex coefficients is the inflation of one over `Gal(L/F)` if and only if its cocycle takes
finitely many values. The coefficients can be any normed commutative ring with
`‖n • x‖ = |n| * ‖x‖` for integers `n`. The inflated L-homomorphism determines the other one, by
`TauCeti.Langlands.LHom.comap_injective`. -/
theorem exists_comap_continuousToGal_eq_iff_finite {E : Type u} [NormedCommRing E]
    [NormSMulClass ℤ E] {A B : _root_.CommHopfAlgCat.{u} E} [Algebra.FiniteType E B]
    {σ : Gal(L/F) →* Aut A} {τ : Gal(L/F) →* Aut B} (hσ : IsOpen (σ.ker : Set Gal(L/F)))
    (hτ : IsOpen (τ.ker : Set Gal(L/F)))
    {φ : LHom (σ.comp (WeilGroup.continuousToGal k F L : WeilGroup k F L →* Gal(L/F)))
      (τ.comp (WeilGroup.continuousToGal k F L : WeilGroup k F L →* Gal(L/F)))} :
    (∃ ψ : LHom σ τ, ψ.comap (WeilGroup.continuousToGal k F L) = φ) ↔
      (Set.range φ.cocycle).Finite := by
  have := LGroup.isTopologicalGroup hτ E
  have := τ.ker.quotient_finite_of_isOpen hτ
  have : τ.ker.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : (pointsAction τ E).ker.FiniteIndex :=
    Subgroup.finiteIndex_of_le (ker_le_ker_pointsAction τ E)
  obtain ⟨a, ha, h⟩ := exists_crossedCocycle_exists_comap_continuousToGal_eq_iff hσ hτ
    (fun _ hc f f' ↦ ((CrossedCocycle.isLocallyConstant_of_hasNoSmallSubgroups hc
      PointTopology.hasNoSmallSubgroups).comp (· • f)).isClosed_fiber f') φ
  rw [h, ← ha]
  exact CrossedCocycle.exists_continuous_comap_eq_iff_finite PointTopology.hasNoSmallSubgroups
    (WeilGroup.denseRange_toGal k F L)
    (fun _ hU _ ↦ WeilGroup.exists_mem_nhds_one_preimage_toGal_subset hU)
    (ha ▸ φ.continuous_cocycle)

/-- **Inflated L-homomorphisms with totally disconnected coefficients.** Let `Gal(L/F)` act on the
source and on the target with open kernels, and let `E` be a totally disconnected topological
commutative ring over which the coordinate ring of the source is projective, for example an
algebraic closure of `ℚ_ℓ`. An L-homomorphism over the Weil group is the inflation of one over
`Gal(L/F)` if and only if the values of its cocycle lie in a compact set. -/
theorem exists_comap_continuousToGal_eq_iff_isCompact {E : Type u} [CommRing E]
    [TopologicalSpace E] [IsTopologicalRing E] [TotallyDisconnectedSpace E]
    {A B : _root_.CommHopfAlgCat.{u} E} [Module.Projective E A]
    {σ : Gal(L/F) →* Aut A} {τ : Gal(L/F) →* Aut B} (hσ : IsOpen (σ.ker : Set Gal(L/F)))
    (hτ : IsOpen (τ.ker : Set Gal(L/F)))
    {φ : LHom (σ.comp (WeilGroup.continuousToGal k F L : WeilGroup k F L →* Gal(L/F)))
      (τ.comp (WeilGroup.continuousToGal k F L : WeilGroup k F L →* Gal(L/F)))} :
    (∃ ψ : LHom σ τ, ψ.comap (WeilGroup.continuousToGal k F L) = φ) ↔
      ∃ K : Set (WithConv (B →ₐ[E] E)), IsCompact K ∧ ∀ w, φ.cocycle w ∈ K := by
  have := LGroup.isTopologicalGroup hτ E
  obtain ⟨a, ha, h⟩ := exists_crossedCocycle_exists_comap_continuousToGal_eq_iff hσ hτ
    (fun _ hc f f' ↦ (CommHopfAlgCat.Hom.isClosed_setOf_smul_eq f f').preimage hc) φ
  rw [h, ← ha]
  exact CrossedCocycle.exists_continuous_comap_eq_iff_isCompact (WeilGroup.denseRange_toGal k F L)
    (fun _ hU _ ↦ WeilGroup.exists_mem_nhds_one_preimage_toGal_subset hU)
    (ha ▸ φ.continuous_cocycle)

end Inflation

end TauCeti.Langlands.LHom
