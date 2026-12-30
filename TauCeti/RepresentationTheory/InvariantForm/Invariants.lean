/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinvariants.Semisimple
public import TauCeti.RepresentationTheory.InvariantForm
import TauCeti.RepresentationTheory.Dual

/-!
# Fixed vectors of a semisimple representation with an invariant form

Let `ρ` be a representation of a group `G` on a vector space `V` over a field `k`, and let `B` be
a bilinear form on `V` invariant under `ρ`. For a fixed vector `x`, the functional `B x` vanishes
on every vector `ρ g v - v`, since `B x (ρ g v) = B (ρ g x) (ρ g v) = B x v`; so it vanishes on the
coinvariant kernel (`TauCeti.Representation.IsInvariantForm.apply_eq_zero_of_mem_coinvariantsKer`).
When `ρ` is semisimple, `V` is spanned by the fixed vectors and the coinvariant kernel
(`Representation.invariants_sup_coinvariantsKer_eq_top`). Hence a fixed vector `x` with `B x ≠ 0`
pairs nontrivially with some fixed vector
(`TauCeti.Representation.IsInvariantForm.exists_mem_invariants_apply_ne_zero`), and if `B` is
nondegenerate on the left, so is its restriction to the fixed vectors
(`TauCeti.Representation.IsInvariantForm.separatingLeft_restrict_invariants`).

For an orthogonal representation this says that the fixed vectors form a nondegenerate subspace.
So a semisimple representation with a nonzero fixed vector that preserves the left-separating
polar form of a quadratic form `Q` fixes a vector `x` with `Q x ≠ 0`
(`TauCeti.Representation.IsInvariantForm.exists_mem_invariants_ne_zero`). Semisimplicity cannot
be dropped: over a field in which `2 ≠ 0`, the unipotent map of `k³` with
`e₁ ↦ e₁`, `e₂ ↦ e₂ - 2 e₁` and `e₃ ↦ e₃ + e₂ - e₁` preserves the nondegenerate quadratic form
`x₁ x₃ + x₂²`, and its fixed vectors form the isotropic line `k e₁`.
`TauCeti.SymplecticForm.isSymplectic_invariants_of_isSemisimpleRepresentation` is derived from
`TauCeti.Representation.IsInvariantForm.separatingLeft_restrict_invariants` for real symplectic
forms.

For a nondegenerate invariant form on a finite-dimensional space the representation is self-dual, so
without any semisimplicity `dim ⟨ρ g v - v⟩ + dim V^G = dim V`
(`TauCeti.Representation.IsInvariantForm.finrank_coinvariantsKer_add_finrank_invariants`).

## Main results

* `TauCeti.Representation.IsInvariantForm.apply_eq_zero_of_mem_coinvariantsKer`: a fixed vector is
  orthogonal to the coinvariant kernel.
* `TauCeti.Representation.IsInvariantForm.finrank_coinvariantsKer_add_finrank_invariants`: for a
  nondegenerate invariant form, the dimensions of the coinvariant kernel and of the space of fixed
  vectors add up to the dimension of the representation.
* `TauCeti.Representation.IsInvariantForm.exists_mem_invariants_apply_ne_zero`: for a semisimple
  representation, a fixed vector `x` with `B x ≠ 0` pairs nontrivially with a fixed vector.
* `TauCeti.Representation.IsInvariantForm.separatingLeft_restrict_invariants`: for a semisimple
  representation, the restriction of a left-separating invariant form to the fixed vectors is
  left-separating.
* `TauCeti.Representation.IsInvariantForm.exists_mem_invariants_ne_zero`: a semisimple
  representation with a nonzero fixed vector, preserving the left-separating polar form of a
  quadratic form `Q`, fixes a vector `x` with `Q x ≠ 0`.
-/

public section

namespace TauCeti.Representation

open LinearMap (BilinForm)

section CommRing

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V} {B : BilinForm k V}

/-- **A fixed vector is orthogonal to the coinvariant kernel** for an invariant form: the
functional `B x` of a fixed vector `x` vanishes on every vector `ρ g v - v`. -/
theorem IsInvariantForm.apply_eq_zero_of_mem_coinvariantsKer (hB : IsInvariantForm ρ B) {x z : V}
    (hx : x ∈ ρ.invariants) (hz : z ∈ _root_.Representation.Coinvariants.ker ρ) : B x z = 0 := by
  suffices h : _root_.Representation.Coinvariants.ker ρ ≤ LinearMap.ker (B x) from h hz
  refine Submodule.span_le.2 ?_
  rintro _ ⟨⟨g, v⟩, rfl⟩
  have h := hB.apply g x v
  rw [(_root_.Representation.mem_invariants ρ x).1 hx g] at h
  simp [h]

end CommRing

section FiniteDimensional

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  {ρ : Representation k G V} {B : BilinForm k V}

/-- **The coinvariant kernel and the fixed vectors have complementary dimensions** for a
representation with a nondegenerate invariant form: `dim ⟨ρ g v - v⟩ + dim V^G = dim V`. The
representation need not be semisimple, and the two subspaces may intersect. -/
theorem IsInvariantForm.finrank_coinvariantsKer_add_finrank_invariants (hB : IsInvariantForm ρ B)
    (hB' : B.Nondegenerate) :
    Module.finrank k (_root_.Representation.Coinvariants.ker ρ) + Module.finrank k ρ.invariants =
      Module.finrank k V := by
  rw [(hB.equivDual hB').invariantsLinearEquiv.finrank_eq,
    ← _root_.Representation.finrank_coinvariants_eq_finrank_invariants_dual, add_comm]
  -- `ρ.Coinvariants` is by definition the quotient `V ⧸ Coinvariants.ker ρ`.
  exact Submodule.finrank_quotient_add_finrank (_root_.Representation.Coinvariants.ker ρ)

end FiniteDimensional

section Field

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V} {B : BilinForm k V} [ρ.IsSemisimpleRepresentation]

/-- **A fixed vector pairs nontrivially with a fixed vector.** For a semisimple representation `ρ`
and an invariant form `B`, a fixed vector `x` with `B x ≠ 0` has `B x y ≠ 0` for some fixed
vector `y`. -/
theorem IsInvariantForm.exists_mem_invariants_apply_ne_zero (hB : IsInvariantForm ρ B) {x : V}
    (hx : x ∈ ρ.invariants) (h : B x ≠ 0) : ∃ y ∈ ρ.invariants, B x y ≠ 0 := by
  by_contra! hcon
  -- `B x` vanishes on the fixed vectors and on the coinvariant kernel, which span `V`.
  have hle : (⊤ : Submodule k V) ≤ LinearMap.ker (B x) := by
    rw [← ρ.invariants_sup_coinvariantsKer_eq_top]
    exact sup_le (fun y hy ↦ hcon y hy) fun z hz ↦ hB.apply_eq_zero_of_mem_coinvariantsKer hx hz
  exact h (LinearMap.ext fun y ↦ hle Submodule.mem_top)

/-- **The fixed vectors of a semisimple representation form a nondegenerate subspace** for a
left-separating invariant form: the restriction of the form to the fixed vectors is
left-separating. -/
theorem IsInvariantForm.separatingLeft_restrict_invariants (hB : IsInvariantForm ρ B)
    (hB' : B.SeparatingLeft) : (B.restrict ρ.invariants).SeparatingLeft := by
  intro x hx
  by_contra hx0
  have h : B x ≠ 0 := fun h ↦ hx0 (Subtype.ext (hB' x fun y ↦ by rw [h, LinearMap.zero_apply]))
  obtain ⟨y, hy, hxy⟩ := hB.exists_mem_invariants_apply_ne_zero x.property h
  exact hxy (hx ⟨y, hy⟩)

/-- **A semisimple representation with a nonzero fixed vector fixes a nonisotropic one.** If `ρ`
is semisimple with `ρ.invariants ≠ ⊥`, and the polar form of a quadratic form `Q` is invariant
under `ρ` and left-separating, then `Q x ≠ 0` for some fixed vector `x`. -/
theorem IsInvariantForm.exists_mem_invariants_ne_zero {Q : QuadraticForm k V}
    (hQ : IsInvariantForm ρ Q.polarBilin) (hQ' : Q.polarBilin.SeparatingLeft)
    (h : ρ.invariants ≠ ⊥) : ∃ x ∈ ρ.invariants, Q x ≠ 0 := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  by_contra! hcon
  refine hx0 (congrArg Subtype.val (hQ.separatingLeft_restrict_invariants hQ' ⟨x, hx⟩ fun y ↦ ?_))
  simp [QuadraticMap.polar, hcon x hx, hcon y y.property, hcon _ (add_mem hx y.property)]

end Field

end TauCeti.Representation
