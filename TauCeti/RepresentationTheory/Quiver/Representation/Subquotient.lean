/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.Representation.StableFlag
import TauCeti.LinearAlgebra.Quotient.Lift

/-!
# The restriction diagram of a quiver representation space

Let `V` be a family of vector spaces indexed by the vertices of a quiver `Q`, `E_V` its
representation space, and `W ⊆ V` a graded subspace. The points of `E_V` stabilizing `W` form a
linear subspace `F_W = RepresentationSpace.invariant W`. A point `x ∈ F_W` makes `W` a
subrepresentation, and so induces a point of `E_W` (restriction to `W`) and a point of `E_(V/W)`
(the quotient representation). Together they give Lusztig's map

`κ : F_W → E_W × E_(V/W)`,

which with the inclusion `ι : F_W → E_V` forms the diagram `E_W × E_(V/W) ← F_W → E_V` defining
the restriction functor on Lusztig's sheaves (Schiffmann (1.14)). The same space `F_W` is the
fibre, over the point `W` of the Grassmannian, of the variety `E_(ν',ν'')` of pairs `(x, W)` that
defines induction (Schiffmann (1.10)).

This file shows that `κ` is the projection of a trivial vector bundle: over a field it is a
surjective linear map, and (over any commutative ring) its kernel, the common fibre, is
`Π_(h : a ⟶ b) Hom(V a / W a, W b)`. For finite-dimensional spaces with dimension vectors
`ν' = dim W` and `ν'' = dim V/W`, its rank is therefore
`Σ_h ν''_(s(h)) ν'_(t(h)) = Σᵢ ν'ᵢ ν''ᵢ − ⟨ν'', ν'⟩`, with `⟨-, -⟩` the Euler form. Consequently
`F_W` has dimension `dim E_W + dim E_(V/W) + Σ_h ν''_(s(h)) ν'_(t(h))`, and is cut out of `E_V`
by `Σ_h ν'_(s(h)) ν''_(t(h))` linear conditions.

These are statements about points and linear subspaces: the Grassmannian and `E_(ν',ν'')` are not
constructed as schemes here.

## Main definitions

* `TauCeti.RepresentationSpace.invariant W`: the points of `E_V` stabilizing a graded subspace `W`.
* `TauCeti.RepresentationSpace.invariantRestrict W` and
  `TauCeti.RepresentationSpace.invariantQuotient W`: the points of `E_W` and of `E_(V/W)` induced by
  a point stabilizing `W`.
* `TauCeti.RepresentationSpace.invariantSubquotient W`: Lusztig's map `κ`, the pair of the two.
* `TauCeti.RepresentationSpace.kerInvariantSubquotientEquiv W`: the kernel of `κ` is
  `Π_(h : a ⟶ b) Hom(V a / W a, W b)`.

## Main results

* `TauCeti.RepresentationSpace.smul_mem_invariant_iff`: `G_V` carries `F_W` to `F_(g W)`.
* `TauCeti.RepresentationSpace.invariantSubquotient_surjective`: over a field, `κ` is surjective.
* `TauCeti.RepresentationSpace.finrank_ker_invariantSubquotient` and
  `TauCeti.RepresentationSpace.finrank_ker_invariantSubquotient_eq_eulerForm`: the rank of `κ` is
  `Σ_(a, b) #(a ⟶ b) · ν''_a · ν'_b = Σᵢ ν'ᵢ ν''ᵢ − ⟨ν'', ν'⟩`.
* `TauCeti.RepresentationSpace.finrank_invariant`: the dimension of `F_W`.
* `TauCeti.RepresentationSpace.finrank_invariant_add_sum`: `F_W` has codimension
  `Σ_(a, b) #(a ⟶ b) · ν'_a · ν''_b` in `E_V`.

## References

* O. Schiffmann, *Lectures on canonical and crystal bases of Hall algebras*, arXiv:0910.4460,
  §1.3, diagrams (1.10) and (1.13), and (1.14).
* G. Lusztig, *Quivers, perverse sheaves, and quantized enveloping algebras*, J. Amer. Math. Soc. 4
  (1991), §§1, 4.
-/

public section

namespace TauCeti

namespace RepresentationSpace

open Module Submodule Finset

universe u v w t

variable {k : Type u} {Q : Type v} [CommRing k] [Quiver.{w} Q]
variable {V : Q → Type t} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

/-! ### The points stabilizing a graded subspace -/

section Invariant

/-- The points of the representation space **stabilizing a graded subspace** `W` of `V`: those `x`
with `x e (W a) ⊆ W b` for every arrow `e : a ⟶ b`, that is, for which `W` is a
subrepresentation. This is the space `F_W` of Schiffmann (1.14), and the fibre over `W` of the
variety of pairs `(x, W)` of Schiffmann (1.10). -/
def invariant (W : ∀ i, Submodule k (V i)) : Submodule k (RepresentationSpace k V) :=
  familyInvariant fun _ : Unit ↦ W

@[simp]
theorem mem_invariant {W : ∀ i, Submodule k (V i)} {x : RepresentationSpace k V} :
    x ∈ invariant W ↔ ∀ (a b : Q) (e : a ⟶ b), ∀ v ∈ W a, x a b e v ∈ W b := by
  simp [invariant]

/-- **`G_V`-equivariance**: `g • x` stabilizes the image of `W` under `g ∈ G_V` exactly when `x`
stabilizes `W`. In particular the stabilizer of `W` in `G_V` acts on `F_W`. -/
theorem smul_mem_invariant_iff (g : ∀ i, LinearMap.GeneralLinearGroup k (V i))
    (W : ∀ i, Submodule k (V i)) {x : RepresentationSpace k V} :
    g • x ∈ invariant (fun i ↦ (W i).map (g i : V i →ₗ[k] V i)) ↔ x ∈ invariant W :=
  smul_mem_familyInvariant_iff g fun _ : Unit ↦ W

variable (W : ∀ i, Submodule k (V i))

/-- The point of `E_W` induced by a point stabilizing `W`: its restriction to the
subrepresentation `W`. -/
def invariantRestrict : invariant W →ₗ[k] RepresentationSpace k fun i ↦ W i where
  toFun x a b e := (x.val a b e).restrict fun v hv ↦ mem_invariant.1 x.property a b e v hv
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem coe_invariantRestrict_apply (x : invariant W) {a b : Q} (e : a ⟶ b) (v : W a) :
    (invariantRestrict W x a b e v : V b) = x.val a b e v :=
  (rfl)

/-- The point of `E_(V/W)` induced by a point stabilizing `W`: the action on the quotient
representation `V / W`. -/
def invariantQuotient : invariant W →ₗ[k] RepresentationSpace k fun i ↦ V i ⧸ W i where
  toFun x a b e := (W a).mapQ (W b) (x.val a b e) fun v hv ↦ mem_invariant.1 x.property a b e v hv
  map_add' _ _ := by
    ext
    rfl
  map_smul' _ _ := by
    ext
    rfl

@[simp]
theorem invariantQuotient_apply_mk (x : invariant W) {a b : Q} (e : a ⟶ b) (v : V a) :
    invariantQuotient W x a b e (Submodule.Quotient.mk v) = Submodule.Quotient.mk (x.val a b e v) :=
  (rfl)

/-- **Lusztig's map `κ : F_W → E_W × E_(V/W)`**: a point stabilizing `W` induces a representation
on the subspace `W` and one on the quotient `V / W`. -/
def invariantSubquotient :
    invariant W →ₗ[k] (RepresentationSpace k fun i ↦ W i) ×
      RepresentationSpace k fun i ↦ V i ⧸ W i :=
  (invariantRestrict W).prod (invariantQuotient W)

@[simp]
theorem invariantSubquotient_apply (x : invariant W) :
    invariantSubquotient W x = (invariantRestrict W x, invariantQuotient W x) :=
  (rfl)

/-- The points in the kernel of `κ` are those killing `W` and taking values in `W`. -/
theorem mem_ker_invariantSubquotient_iff {x : invariant W} :
    x ∈ LinearMap.ker (invariantSubquotient W) ↔
      ∀ (a b : Q) (e : a ⟶ b), (∀ v ∈ W a, x.val a b e v = 0) ∧ ∀ v, x.val a b e v ∈ W b := by
  simp only [LinearMap.mem_ker, invariantSubquotient_apply, Prod.mk_eq_zero]
  constructor
  · rintro ⟨h₁, h₂⟩ a b e
    refine ⟨fun v hv ↦ ?_, fun v ↦ ?_⟩
    · simpa using congrArg (fun y : RepresentationSpace k fun i ↦ W i ↦ (y a b e ⟨v, hv⟩ : V b)) h₁
    · simpa [Submodule.Quotient.mk_eq_zero] using
        congrArg (fun z : RepresentationSpace k fun i ↦ V i ⧸ W i ↦
          z a b e (Submodule.Quotient.mk v)) h₂
  · intro h
    refine ⟨?_, ?_⟩
    · ext a b e v
      simp [(h a b e).1 v v.property]
    · ext a b e v
      simp [(Submodule.Quotient.mk_eq_zero (W b)).2 ((h a b e).2 v)]

/-- The point of the kernel of `κ` defined by maps `V a / W a → W b` along the arrows. -/
private def ofQuotientToSub :
    (∀ (a b : Q) (_ : a ⟶ b), (V a ⧸ W a) →ₗ[k] W b) →ₗ[k]
      LinearMap.ker (invariantSubquotient W) where
  toFun f := ⟨⟨fun a b e ↦ (W b).subtype ∘ₗ f a b e ∘ₗ (W a).mkQ,
      mem_invariant.2 fun a b e v _ ↦ by simp⟩,
    (mem_ker_invariantSubquotient_iff W).2 fun a b e ↦
      ⟨fun v hv ↦ by simp [(Submodule.Quotient.mk_eq_zero (W a)).2 hv], fun v ↦ by simp⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The kernel of `κ`**: a point stabilizing `W` and inducing zero on `W` and on `V / W` is the
same as a family of maps `V a / W a → W b` along the arrows `a ⟶ b`. -/
noncomputable def kerInvariantSubquotientEquiv :
    LinearMap.ker (invariantSubquotient W) ≃ₗ[k] ∀ (a b : Q) (_ : a ⟶ b), (V a ⧸ W a) →ₗ[k] W b :=
  (LinearEquiv.ofBijective (ofQuotientToSub W) ⟨fun f g hfg ↦ by
    funext a b e
    refine (W a).linearMap_qext (LinearMap.ext fun v ↦ Subtype.ext ?_)
    exact congrArg (fun x : LinearMap.ker (invariantSubquotient W) ↦ x.val.val a b e v) hfg,
    fun x ↦ by
    have h := (mem_ker_invariantSubquotient_iff W).1 x.property
    refine ⟨fun a b e ↦ (W a).liftQ ((x.val.val a b e).codRestrict (W b) (h a b e).2)
      fun v hv ↦ Subtype.ext ((h a b e).1 v hv), ?_⟩
    ext a b e v
    rfl⟩).symm

@[simp]
theorem coe_kerInvariantSubquotientEquiv_symm_apply
    (f : ∀ (a b : Q) (_ : a ⟶ b), (V a ⧸ W a) →ₗ[k] W b) {a b : Q} (e : a ⟶ b) (v : V a) :
    ((kerInvariantSubquotientEquiv W).symm f).val.val a b e v =
      f a b e (Submodule.Quotient.mk v) :=
  (rfl)

@[simp]
theorem coe_kerInvariantSubquotientEquiv_apply_mk (x : LinearMap.ker (invariantSubquotient W))
    {a b : Q} (e : a ⟶ b) (v : V a) :
    (kerInvariantSubquotientEquiv W x a b e (Submodule.Quotient.mk v) : V b) =
      x.val.val a b e v := by
  obtain ⟨f, rfl⟩ := (kerInvariantSubquotientEquiv W).symm.surjective x
  rw [LinearEquiv.apply_symm_apply, coe_kerInvariantSubquotientEquiv_symm_apply]

end Invariant

/-! ### Over a field: surjectivity and dimensions -/

section Field

variable {k : Type u} [Field k] {V : Q → Type t} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  (W : ∀ i, Submodule k (V i))

/-- **`κ` is surjective** over a field: any representations `y` on `W` and `z` on `V / W` are
induced by a single point stabilizing `W`. -/
theorem invariantSubquotient_surjective : Function.Surjective (invariantSubquotient W) := by
  rintro ⟨y, z⟩
  -- Arrow by arrow, one map `V a → V b` taking `W a` into `W b` induces `y` and `z`.
  choose x hx hy hz using fun (a b : Q) (e : a ⟶ b) ↦
    Submodule.exists_restrict_eq_and_mapQ_eq (y a b e) (z a b e)
  exact ⟨⟨x, mem_invariant.2 fun a b e v hv ↦ hx a b e hv⟩,
    Prod.ext (RepresentationSpace.ext hy) (RepresentationSpace.ext hz)⟩

variable [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [∀ i, FiniteDimensional k (V i)]

/-- **The rank of `κ`**: for a finite quiver, the kernel of `κ : F_W → E_W × E_(V/W)` has
dimension `Σ_(a, b) #(a ⟶ b) · dim (V a / W a) · dim W b`. -/
theorem finrank_ker_invariantSubquotient :
    finrank k (LinearMap.ker (invariantSubquotient W)) =
      ∑ a, ∑ b, Fintype.card (a ⟶ b) * (finrank k (V a ⧸ W a) * finrank k (W b)) := by
  rw [(kerInvariantSubquotientEquiv W).finrank_eq]
  simp [Module.finrank_pi_fintype, Module.finrank_linearMap]

/-- **The rank of `κ` through the Euler form** (Schiffmann (1.14)): with `ν' = dim W` and
`ν'' = dim V/W`, the kernel of `κ` has dimension `Σᵢ ν'ᵢ ν''ᵢ − ⟨ν'', ν'⟩`. -/
theorem finrank_ker_invariantSubquotient_eq_eulerForm :
    (finrank k (LinearMap.ker (invariantSubquotient W)) : ℤ) =
      (∑ i, (finrank k (W i) : ℤ) * finrank k (V i ⧸ W i)) -
        eulerForm Q (fun i ↦ (finrank k (V i ⧸ W i) : ℤ)) fun i ↦ (finrank k (W i) : ℤ) := by
  rw [finrank_ker_invariantSubquotient, eulerForm_eq_sum_card]
  push_cast
  simp only [mul_comm (finrank k (W _) : ℤ), sub_sub_cancel]

/-- **The dimension of `F_W`**: for a finite quiver, the points stabilizing `W` form a space of
dimension `dim E_W + dim E_(V/W) + Σ_(a, b) #(a ⟶ b) · dim (V a / W a) · dim W b`. This is also
the rank of the variety of pairs `(x, W)` over the Grassmannian. -/
theorem finrank_invariant :
    finrank k (invariant W) =
      finrank k (RepresentationSpace k fun i ↦ W i) +
        finrank k (RepresentationSpace k fun i ↦ V i ⧸ W i) +
          ∑ a, ∑ b, Fintype.card (a ⟶ b) * (finrank k (V a ⧸ W a) * finrank k (W b)) := by
  rw [← finrank_ker_invariantSubquotient, ← (invariantSubquotient W).finrank_range_add_finrank_ker,
    LinearMap.range_eq_top.2 (invariantSubquotient_surjective W),
    finrank_top, Module.finrank_prod]

/-- **The codimension of `F_W` in `E_V`**: for a finite quiver, the points stabilizing `W` are cut
out of `E_V` by `Σ_(a, b) #(a ⟶ b) · dim W a · dim (V b / W b)` linear conditions, the
off-diagonal blocks `W a → V b / W b` that must vanish. -/
theorem finrank_invariant_add_sum :
    finrank k (invariant W) +
        ∑ a, ∑ b, Fintype.card (a ⟶ b) * (finrank k (W a) * finrank k (V b ⧸ W b)) =
      finrank k (RepresentationSpace k V) := by
  rw [finrank_invariant, finrank_eq, finrank_eq, finrank_eq]
  simp only [← (W _).finrank_quotient_add_finrank, ← sum_add_distrib]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  ring

end Field

end RepresentationSpace

end TauCeti
