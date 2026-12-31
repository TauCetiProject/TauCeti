/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinduced.Precomp
public import TauCeti.RepresentationTheory.HeckeAlgebra.Spherical.Character
public import TauCeti.RepresentationTheory.Smooth.Basic
import TauCeti.Algebra.Group.Subgroup.SplitKernel
import TauCeti.RepresentationTheory.Coinduced.Spherical

/-!
# Restricting smooth induction to a factor of the group

Let `j : L → G` be a homomorphism of topological groups with a retraction `p : G → L` whose kernel
commutes with `j(L)`. Then `G` is the product of `L` and the kernel of `p`, for example a group over
the finite adeles, its component at a place `v` and the group of adelic points with trivial
component at `v`. Let `B ≤ G` be a subgroup that corresponds to `C ≤ L`, in the sense that
`j(C) ≤ B` and `p(B) ≤ C`, let `σ` be a representation of `B`, and let `τ` be the representation of
`C` given by `σ` and `j`.

For `h` in the kernel of `p`, a function `f` in the coinduction of `σ` gives the function
`l ↦ f (j l * h)` in the coinduction of `τ`. These maps are equivariant for `L`, and together they
are injective (`Representation.coindRestrictFactor`, `Representation.coindRestrictFactor_ext`).
Conversely, suppose that `G` is nonarchimedean, that `j` and `p` are continuous and
that `σ` is smooth. Then every value of a function in the coinduction of `τ` that is fixed by an
open subgroup `K ≤ L` is the value of a smooth vector in the coinduction of `σ` fixed by `K`. Hence,
if the Hecke algebra of `K` acts through a character `χ` on the nonzero space of `K`-fixed vectors
of the coinduction of `τ` from `C` to `L`, it acts through `χ` on the nonzero space of `K`-fixed
vectors of the smooth coinduction of `σ` from `B` to `G`. This computes the local spherical
characters of an adelically induced representation from the representations induced at one place.

## Main results

* `Representation.exists_mem_smoothVectors_coind_val_eq`: smooth vectors with a given value.
* `Representation.HasSphericalCharacter.smoothVectors_coind`: the character of the Hecke algebra.

## References

* D. Bump, *Automorphic Forms and Representations*, §§3.3 and 4.5.
-/

public section

open TauCeti

namespace Representation

section Semiring

variable {A G L W : Type*} [Semiring A] [Group G] [Group L] [AddCommMonoid W] [Module A W]
  {B : Subgroup G} {C : Subgroup L} {j : L →* G} {p : G →* L}
  {σ : Representation A B W} {τ : Representation A C W}

variable [TopologicalSpace G] [NonarchimedeanGroup G] [TopologicalSpace L]

/-- **Smooth coinduced vectors with a given value.** Let `p : G → L` be a retraction of `j` whose
kernel commutes with the image of `j`, and let `B ≤ G` correspond to `C ≤ L`. Let `K ≤ L` be an open
subgroup and let `w` be a smooth vector of `σ` that is fixed by `C ∩ l K l⁻¹`. Then some smooth
vector of the coinduction of `σ` is fixed by `j(K)` and has the value `w` at `j l`. -/
theorem exists_mem_smoothVectors_coind_val_eq (hj : C ≤ B.comap j)
    (hτ : ∀ x : C, τ x = σ ⟨j x, hj x.property⟩) (hp : B ≤ C.comap p) (hpc : Continuous p)
    (hjc : Continuous j) (hpj : ∀ l, p (j l) = l) (hcomm : ∀ h ∈ p.ker, ∀ l, Commute h (j l))
    {K : Subgroup L} (hK : IsOpen (K : Set L)) (l : L) {w : W}
    (hw : IsOpen (σ.stabilizer w : Set B)) (hwK : ∀ c : C, l⁻¹ * c * l ∈ K → τ c w = w) :
    ∃ f ∈ (σ.coind B.subtype).smoothVectors,
      K.map j ≤ (σ.coind B.subtype).stabilizer f ∧ f.val (j l) = w := by
  obtain ⟨U, hU, hUw⟩ := exists_mem_nhds_one_forall_apply_eq hw 1
  obtain ⟨J, hJU⟩ := NonarchimedeanGroup.is_nonarchimedean U hU
  -- `c g = g * j (p g)⁻¹` is the part of `g` in the kernel of `p`
  let c : G →* G := p.ker.subtype.comp <| (MonoidHom.fst _ _).comp
    (p.mulEquivKerProdOfRightInverse j hpj fun x l ↦ (hcomm x x.property l).symm).toMonoidHom
  have hc (g : G) : c g = g * (j (p g))⁻¹ :=
    p.coe_mulEquivKerProdOfRightInverse_fst j hpj (fun x l ↦ (hcomm x x.property l).symm) g
  have hcj (l : L) : c (j l) = 1 := by simp [hc, hpj]
  let K' : Subgroup G := K.comap p ⊓ (J : Subgroup G).comap c
  have hK' : IsOpen (K' : Set G) := (hK.preimage hpc).inter
    (J.isOpen.preimage (continuous_id.mul (hjc.comp hpc).inv))
  obtain ⟨f, hf, h1, -⟩ := σ.exists_coindV_le_stabilizer_val_eq (K := K') (j l) (w := w) <| by
    intro b hb
    obtain ⟨hbK, hbJ⟩ := hb
    have hbC : p b ∈ C := hp b.property
    let b₀ : B := ⟨j (p b), hj hbC⟩
    have hb₀ : σ b₀ w = w := by
      rw [← hτ ⟨p b, hbC⟩]
      exact hwK _ (by simpa [hpj] using hbK)
    have hcb : ((b * b₀⁻¹ : B) : G) ∈ (J : Subgroup G) := by
      have : c b ∈ (J : Subgroup G) := by simpa [hcj] using hbJ
      simpa [hc, b₀] using this
    have := hUw (b * b₀⁻¹) (by simpa using hJU hcb)
    rw [← inv_mul_cancel_right b b₀, map_mul, mul_apply_eq_comp, hb₀, this]
  refine ⟨f, mem_smoothVectors_iff_exists_openSubgroup.2 ⟨⟨K', hK'⟩, hf⟩, le_trans ?_ hf, h1⟩
  rintro _ ⟨k, hk, rfl⟩
  exact ⟨by simpa [hpj] using hk, by simp [hcj]⟩

end Semiring

section CommSemiring

variable {A G L W : Type*} [CommSemiring A] [Group G] [Group L] [AddCommMonoid W] [Module A W]
  {B : Subgroup G} {C : Subgroup L} {j : L →* G} {p : G →* L}
  {σ : Representation A B W} {τ : Representation A C W}
  [TopologicalSpace G] [NonarchimedeanGroup G] [TopologicalSpace L]

/-- **The spherical character of a smooth coinduction at a factor.** Let `p : G → L` be a retraction
of `j` whose kernel commutes with the image of `j`, let `B ≤ G` correspond to `C ≤ L`, and let `σ`
be smooth. If the Hecke algebra of an open subgroup `K ≤ L` acts through `χ` on the nonzero space of
`K`-fixed vectors of the coinduction of `τ` from `C` to `L`, then it acts through `χ` on the nonzero
space of `K`-fixed vectors of the smooth coinduction of `σ` from `B` to `G`. -/
theorem HasSphericalCharacter.smoothVectors_coind [σ.IsSmooth]
    (hj : C ≤ B.comap j) (hτ : ∀ x : C, τ x = σ ⟨j x, hj x.property⟩) (hp : B ≤ C.comap p)
    (hpc : Continuous p) (hjc : Continuous j) (hpj : ∀ l, p (j l) = l)
    (hcomm : ∀ h ∈ p.ker, ∀ l, Commute h (j l))
    {K : Subgroup L} (hK : IsOpen (K : Set L)) {χ : K.HeckeFunctionAlgebra A →ₐ[A] A}
    (h : (τ.coind C.subtype).HasSphericalCharacter K χ) :
    HasSphericalCharacter K ((σ.coind B.subtype).smoothVectors.toRepresentation.comp j) χ := by
  refine h.of_forall_intertwiningMap
    (fun h : p.ker ↦ (coindRestrictFactor hj hτ (hcomm h h.property)).comp
      ((σ.coind B.subtype).smoothVectors.subtype.res j))
    (fun f f' hf ↦ Subtype.ext (coindRestrictFactor_ext hj hτ hpj hcomm fun h ↦ by
      simpa using hf h)) ?_
  -- a nonzero value of a `K`-fixed vector of the coinduction of `τ` is a value of a vector of the
  -- coinduction of `σ`
  have := h.nontrivial
  obtain ⟨F, hF⟩ := exists_ne (0 : weightSpace ((τ.coind C.subtype).comp K.subtype) 1)
  have hFK := mem_weightSpace_comp_subgroup_subtype_one_iff.1 F.property
  obtain ⟨l, hl⟩ : ∃ l, F.val.val l ≠ 0 := by
    by_contra! h0
    exact hF (Subtype.ext (Subtype.ext (funext h0)))
  obtain ⟨f, hf, hfK, hfl⟩ := exists_mem_smoothVectors_coind_val_eq hj hτ hp hpc hjc hpj hcomm hK l
    (IsSmooth.isOpen_stabilizer (ρ := σ) (F.val.val l)) fun c hc ↦ by
      have h1 := congrArg (fun F : τ.coindV C.subtype ↦ F.val l) (hFK _ hc)
      have h2 := F.val.property c l
      simp only [coe_coind_apply] at h1
      rw [← h2, ← h1]
      simp [mul_assoc]
  refine ⟨⟨⟨f, hf⟩, mem_weightSpace_comp_subgroup_subtype_one_iff.2 fun k hk ↦ Subtype.ext ?_⟩, 0,
    fun h0 ↦ hl ?_⟩
  · rw [MonoidHom.comp_apply, Subrepresentation.coe_toRepresentation_apply]
    exact mem_stabilizer.1 (hfK ⟨k, hk, rfl⟩)
  rw [← hfl]
  simpa using congrArg (fun F ↦ F.val.val.val (j l)) h0

end CommSemiring

end Representation
