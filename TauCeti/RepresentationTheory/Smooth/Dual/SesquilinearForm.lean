/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.InvariantForm.Hermitian
public import TauCeti.RepresentationTheory.LinearCharacter.Eigenspace
public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.RepresentationTheory.Smooth.Dual.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import TauCeti.LinearAlgebra.SesquilinearForm.Separating
import TauCeti.RepresentationTheory.Smooth.Averaging
import TauCeti.RepresentationTheory.Smooth.Dual.Annihilator

/-!
# Smooth linear forms as pairings with vectors

Let `ρ` be a smooth representation over a field with an involution, for instance a unitary
representation over `ℂ`, and let `B` be a definite invariant sesquilinear form on `ρ`. Let `K` be a
compact subgroup for which the space of vectors fixed by `K` is finite-dimensional. Then the
linear forms on `ρ` fixed by `K` are the pairings `B v` with the vectors `v` fixed by `K`. This
holds on the fixed vectors by dimension. A linear form fixed by `K` that vanishes on the fixed
vectors is zero, because on the finite-dimensional span of a `K`-orbit it is the pairing with a
fixed vector.

If the pro-order of `K` is invertible in the field, the same holds for every invariant form which
separates the vectors in its second variable, because averaging over `K` projects onto the vectors
fixed by `K`.

If `ρ` is irreducible and admissible, a nonzero invariant sesquilinear form `B`, definite or not,
identifies `ρ` with its smooth dual by the conjugate-linear map `v ↦ B v`. This assumes that the
compact open subgroups of the group of pro-order invertible in the field form a neighbourhood basis
of `1`, as they do over `ℂ` for a locally profinite group.

## Main definitions

* `Representation.IsInvariantSesqForm.toSmoothDual`: the equivariant conjugate-linear map
  `v ↦ B v` from a smooth representation to its smooth dual.

## Main results

* `Representation.IsInvariantSesqForm.eq_zero_of_forall_le_stabilizer`: a fixed linear form is
  zero if it vanishes on the fixed vectors.
* `Representation.IsInvariantSesqForm.exists_forall_apply_eq`: for a definite invariant
  sesquilinear form on a smooth representation, a linear form fixed by a compact subgroup `K`
  with finite-dimensional space of fixed vectors is the pairing with a vector fixed by `K`.
* `Representation.IsInvariantSesqForm.exists_forall_apply_eq_of_separatingRight`: the same for an
  invariant form that separates vectors in its second variable, if the pro-order of `K` is
  invertible in the field.
* `Representation.IsInvariantSesqForm.toSmoothDual_bijective`: for a nonzero form on an
  irreducible admissible representation, `v ↦ B v` is a bijection onto the smooth dual, if the
  compact open subgroups of invertible pro-order form a neighbourhood basis of `1`.
* `Representation.IsInvariantSesqForm.charEigenspace_dual_smoothDual_eq_bot_iff`: if `v ↦ B v` is a
  bijection onto the smooth dual, a character of a subgroup occurs in the linear forms on `ρ` if and
  only if the conjugate character occurs in the linear forms on the smooth dual.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §5, pp. 22–26.
-/

public section

open Module

namespace Representation.IsInvariantSesqForm

section SmoothDual

variable {R G V : Type*} [CommSemiring R] [StarRing R] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommMonoid V] [Module R V] {ρ : Representation R G V}
  {B : V →ₗ⋆[R] V →ₗ[R] R}

/-- The pairing with a vector of a smooth representation is a smooth linear form. -/
theorem apply_mem_smoothVectors [IsSmooth ρ] (hB : IsInvariantSesqForm ρ B) (v : V) :
    B v ∈ ρ.dual.smoothVectors :=
  mem_smoothVectors_iff.2 (Subgroup.isOpen_mono (H₁ := ρ.stabilizer v) (fun g hg ↦
    mem_stabilizer.2 (by rw [hB.dual_apply, mem_stabilizer.1 hg]))
      (IsSmooth.isOpen_stabilizer v))

/-- An invariant sesquilinear form `B` on a smooth representation, as the conjugate-linear map
`v ↦ B v` to the smooth dual. -/
def toSmoothDual [IsSmooth ρ] (hB : IsInvariantSesqForm ρ B) :
    V →ₗ⋆[R] ρ.dual.smoothVectors.toSubmodule :=
  B.codRestrict _ hB.apply_mem_smoothVectors

/-- The smooth linear form attached to `v` is `B v`. -/
@[simp]
theorem coe_toSmoothDual_apply [IsSmooth ρ] (hB : IsInvariantSesqForm ρ B) (v : V) :
    (hB.toSmoothDual v : Dual R V) = B v :=
  (rfl)

/-- The conjugate-linear map `v ↦ B v` to the smooth dual is equivariant. -/
theorem toSmoothDual_equivariant [IsSmooth ρ] (hB : IsInvariantSesqForm ρ B) (g : G) (v : V) :
    hB.toSmoothDual (ρ g v) = ρ.smoothDual g (hB.toSmoothDual v) :=
  Subtype.ext (hB.dual_apply g v).symm

end SmoothDual

section CommRing

variable {R G V : Type*} [CommRing R] [StarRing R] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommGroup V] [Module R V] {ρ : Representation R G V}
  {B : V →ₗ⋆[R] V →ₗ[R] R}

/-- **Equivariant linear forms on the smooth dual.** Let `B` be an invariant sesquilinear form on a
smooth representation `ρ` for which `v ↦ B v` is a bijection onto the smooth dual, let `H` be a
group with a homomorphism to `G`, and let `χ` and `χ'` be conjugate characters of `H`, that is,
`χ'(h) = star (χ(h))`. Then the smooth dual has a nonzero linear form on which `H` acts by `χ'` if
and only if `ρ` has one on which `H` acts by `χ`. -/
theorem charEigenspace_dual_smoothDual_eq_bot_iff [IsSmooth ρ] (hB : IsInvariantSesqForm ρ B)
    (hbij : Function.Bijective hB.toSmoothDual) {H : Type*} [Group H] (φ : H →* G)
    {χ χ' : H →* Rˣ} (hχ : ∀ h, star (χ h : R) = χ' h) :
    charEigenspace (dual (ρ.smoothDual.comp φ)) χ' = ⊥ ↔
      charEigenspace (dual (ρ.comp φ)) χ = ⊥ := by
  -- A form `ℓ` on `ρ` corresponds to the form `B v ↦ star (ℓ v)` on the smooth dual.
  let e := LinearEquiv.ofBijective hB.toSmoothDual hbij
  let E : Dual R V ≃ₗ⋆[R] Dual R ρ.dual.smoothVectors.toSubmodule :=
    e.arrowCongr (starLinearEquiv R)
  have hE (ℓ : Dual R V) (v : V) : E ℓ (e v) = star (ℓ v) := by simp [E]
  have hρ (h : H) (v : V) : (ρ.smoothDual.comp φ) h (e v) = e ((ρ.comp φ) h v) := by
    simp only [e, LinearEquiv.ofBijective_apply, MonoidHom.comp_apply, hB.toSmoothDual_equivariant]
  have hχ' (h : H) : (((χ' h)⁻¹ : Rˣ) : R) = star (((χ h)⁻¹ : Rˣ) : R) := by
    rw [← Units.coe_star, star_inv, Units.ext ((Units.coe_star _).trans (hχ h))]
  rw [Submodule.eq_bot_iff, Submodule.eq_bot_iff, E.surjective.forall]
  refine forall_congr' fun ℓ ↦ imp_congr ?_ E.map_eq_zero_iff
  rw [mem_charEigenspace_dual_iff (V := ρ.dual.smoothVectors.toSubmodule),
    mem_charEigenspace_dual_iff]
  refine forall_congr' fun h ↦ e.surjective.forall.trans (forall_congr' fun v ↦ ?_)
  rw [hρ, hE, hE, hχ', ← star_mul', star_inj]

end CommRing

section Field

variable {k G V : Type*} [Field k] [StarRing k] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommGroup V] [Module k V] {ρ : Representation k G V}
  {B : V →ₗ⋆[k] V →ₗ[k] k}

/-- A linear form fixed by a compact subgroup `K` is zero if it vanishes on the vectors fixed
by `K`, for a smooth representation with a definite invariant sesquilinear form. -/
theorem eq_zero_of_forall_le_stabilizer [IsSmooth ρ] (hB : IsInvariantSesqForm ρ B)
    (hdef : ∀ x, x ≠ 0 → B x x ≠ 0) (K : Subgroup G) [CompactSpace K] {l : Dual k V}
    (hl : K ≤ ρ.dual.stabilizer l)
    (h0 : ∀ v, K ≤ ρ.stabilizer v → l v = 0) : l = 0 := by
  ext w
  have : SeparatelyContinuousMul K := K.toSubmonoid.separatelyContinuousMul
  let σ : Representation k K V := ρ.comp K.subtype
  have : IsSmooth σ := IsSmooth.comp continuous_subtypeVal
  -- The span `W` of the orbit of `w` is finite-dimensional, so `l` is a pairing on `W`.
  let W := Submodule.span k (Set.range fun g : K ↦ σ g w)
  have : Finite (K ⧸ σ.stabilizer w) := Subgroup.finite_quotient_of_finiteIndex
  have : FiniteDimensional k W :=
    FiniteDimensional.span_of_finite k (σ.range_orbitMap w ▸ Set.finite_range _)
  have hW : ∀ x : W, x ≠ 0 → (B.comp W.subtype).compl₂ W.subtype x x ≠ 0 :=
    fun x hx ↦ hdef x (Subtype.coe_ne_coe.2 hx)
  obtain ⟨v, hv⟩ := (LinearMap.bijective_of_apply_self_ne_zero hW).2 (l ∘ₗ W.subtype)
  replace hv (x : V) (hx : x ∈ W) : B v x = l x := LinearMap.congr_fun hv ⟨x, hx⟩
  -- The vector `v` is unique, so it is fixed by `K`.
  have hvK : K ≤ ρ.stabilizer v := fun g hg ↦ mem_stabilizer.2 <| by
    refine congrArg Subtype.val (LinearMap.eq_of_forall_sesq_eq hW
      (u := ⟨ρ g v, σ.apply_mem_span_range_apply w ⟨g, hg⟩ v.property⟩) (v := v) fun x ↦ ?_)
    have hx : ρ g⁻¹ x ∈ W := σ.apply_mem_span_range_apply w ⟨g⁻¹, inv_mem hg⟩ x.property
    have hlx := mem_stabilizer_dual_iff.1 (hl (inv_mem hg)) (x : V)
    simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, Submodule.subtype_apply]
    rw [hB.apply_left, hv _ hx, hv _ x.property, hlx]
  have hv0 : (v : V) = 0 := not_not.1 fun h ↦ hdef v h ((hv v v.property).trans (h0 v hvK))
  rw [← hv w (Submodule.subset_span ⟨1, by simp⟩), hv0, map_zero]

/-- **Fixed linear forms are pairings with fixed vectors.** Let `B` be a definite invariant
sesquilinear form on a smooth representation `ρ`. If the vectors fixed by the compact subgroup
`K` form a finite-dimensional space, then each linear form fixed by `K` is the pairing `B v` with a
vector `v` fixed by `K`. -/
theorem exists_forall_apply_eq [IsSmooth ρ] (hB : IsInvariantSesqForm ρ B)
    (hdef : ∀ x, x ≠ 0 → B x x ≠ 0) (K : Subgroup G) [CompactSpace K]
    [FiniteDimensional k (invariants (ρ.comp K.subtype))] {l : Dual k V}
    (hl : K ≤ ρ.dual.stabilizer l) :
    ∃ v, K ≤ ρ.stabilizer v ∧ ∀ w, B v w = l w := by
  let F := invariants (ρ.comp K.subtype)
  -- The form is definite on `F`, so each linear form on `F` is the pairing with a vector of `F`.
  obtain ⟨u, hu⟩ := (LinearMap.bijective_of_apply_self_ne_zero
    (B := (B.comp F.subtype).compl₂ F.subtype)
    fun x hx ↦ hdef x (Subtype.coe_ne_coe.2 hx)).2 (l ∘ₗ F.subtype)
  have huK := mem_invariants_comp_subtype_iff.1 u.property
  refine ⟨u, huK, fun w ↦ sub_eq_zero.1 (LinearMap.congr_fun
    (hB.eq_zero_of_forall_le_stabilizer hdef K (l := B u - l) (fun g hg ↦ ?_) fun v hv ↦ ?_) w)⟩
  · rw [mem_stabilizer, map_sub, hB.dual_apply, mem_stabilizer.1 (huK hg),
      mem_stabilizer.1 (hl hg)]
  · exact sub_eq_zero.2 (LinearMap.congr_fun hu ⟨v, mem_invariants_comp_subtype_iff.2 hv⟩)

/-- **Fixed linear forms are pairings with fixed vectors, for a form separating on the right.** Let
`B` be an invariant sesquilinear form on a smooth representation `ρ` which separates the vectors in
its second variable. If the compact subgroup `K` has pro-order invertible in the field and the
vectors fixed by `K` form a finite-dimensional space, then each linear form fixed by `K` is the
pairing `B v` with a vector `v` fixed by `K`. For a definite form no condition on the pro-order is
needed, by `Representation.IsInvariantSesqForm.exists_forall_apply_eq`. -/
theorem exists_forall_apply_eq_of_separatingRight [IsSmooth ρ] (hB : IsInvariantSesqForm ρ B)
    (hr : B.SeparatingRight) (K : Subgroup G) [CompactSpace K] (hK : TauCeti.HasUnitProOrder k K)
    [FiniteDimensional k (invariants (ρ.comp K.subtype))] {l : Dual k V}
    (hl : K ≤ ρ.dual.stabilizer l) :
    ∃ v, K ≤ ρ.stabilizer v ∧ ∀ w, B v w = l w := by
  let σ : Representation k K V := ρ.comp K.subtype
  have : IsSmooth σ := IsSmooth.comp continuous_subtypeVal
  -- Both `l` and the pairings with vectors fixed by `K` are determined by their values on the
  -- space `F` of vectors fixed by `K`, onto which the average `e` over `K` projects.
  let e := σ.smoothAverage hK
  let F := invariants σ
  have hBe (y z : V) : B y (e z) = B (e y) z :=
    σ.isSelfAdjoint_smoothAverage hK B (fun j y z ↦ hB.apply j y z) z y
  have heF (z : V) (hz : z ∈ F) : e z = z := σ.smoothAverage_apply_of_mem_invariants hK hz
  have hD : (B.domRestrict₁₂ F F).SeparatingRight := fun u hu ↦ Subtype.ext <| hr u fun y ↦ by
    rw [← heF u u.property, hBe]
    simpa only [LinearMap.domRestrict₁₂_apply] using
      hu ⟨e y, σ.smoothAverage_apply_mem_invariants hK y⟩
  obtain ⟨v, hv⟩ := hD.surjective (l ∘ₗ F.subtype)
  have hv' (w : V) : B v (e w) = l (e w) := by
    simpa only [LinearMap.domRestrict₁₂_apply, LinearMap.comp_apply, Submodule.subtype_apply]
      using LinearMap.congr_fun hv ⟨e w, σ.smoothAverage_apply_mem_invariants hK w⟩
  refine ⟨v, mem_invariants_comp_subtype_iff.1 v.property, fun w ↦ ?_⟩
  rw [← heF v v.property, ← hBe, hv']
  exact σ.map_smoothAverage_of_forall_apply_eq hK l fun g ↦ by
    simpa [σ] using mem_stabilizer_dual_iff.1 (hl g.property) w

/-- **A nonzero invariant sesquilinear form identifies an irreducible admissible representation with
its smooth dual**, by the conjugate-linear map `v ↦ B v`, if the compact open subgroups of `G` of
pro-order invertible in `k` form a neighbourhood basis of `1`. In particular the smooth dual of an
irreducible unitary admissible representation of a locally profinite group is its complex
conjugate. -/
theorem toSmoothDual_bijective [IsAdmissible ρ] (hρ : ρ.IsIrreducible)
    (hG : TauCeti.HasCofinalUnitProOrder k G) (hB : IsInvariantSesqForm ρ B) (hB0 : B ≠ 0) :
    Function.Bijective hB.toSmoothDual := by
  have := hρ.smoothDual hG
  -- The kernel and the range are subrepresentations.
  let K : Subrepresentation ρ := ⟨LinearMap.ker hB.toSmoothDual, fun g v hv ↦ by
    rw [LinearMap.mem_ker] at hv ⊢
    rw [hB.toSmoothDual_equivariant, hv, map_zero]⟩
  let R : Subrepresentation ρ.smoothDual := ⟨LinearMap.range hB.toSmoothDual, by
    rintro g _ ⟨v, rfl⟩
    exact ⟨ρ g v, hB.toSmoothDual_equivariant g v⟩⟩
  have h0 : hB.toSmoothDual ≠ 0 := fun h ↦ hB0 <| LinearMap.ext fun v ↦ by
    rw [← hB.coe_toSmoothDual_apply, h, LinearMap.zero_apply, ZeroMemClass.coe_zero,
      LinearMap.zero_apply]
  have hK : K = ⊥ := (eq_bot_or_eq_top K).resolve_right fun h ↦
    h0 (LinearMap.ker_eq_top.1 (congrArg Subrepresentation.toSubmodule h))
  have hR : R = ⊤ := (eq_bot_or_eq_top R).resolve_left fun h ↦
    h0 (LinearMap.range_eq_bot.1 (congrArg Subrepresentation.toSubmodule h))
  exact ⟨(injective_iff_map_eq_zero _).2
      ((Submodule.eq_bot_iff _).1 (congrArg Subrepresentation.toSubmodule hK)),
    LinearMap.range_eq_top.1 (congrArg Subrepresentation.toSubmodule hR)⟩

end Field

end Representation.IsInvariantSesqForm
