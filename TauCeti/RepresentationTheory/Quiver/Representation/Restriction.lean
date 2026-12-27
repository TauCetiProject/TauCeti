/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.Representation.StableFlag
import Mathlib.RingTheory.Finiteness.Prod
import TauCeti.LinearAlgebra.Projection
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
the restriction functor on Lusztig's sheaves (Schiffmann (1.13)). The same space `F_W` is the
fibre, over the point `W` of the Grassmannian, of the variety `E_(ν',ν'')` of pairs `(x, W)` that
defines induction (Schiffmann (1.10)). Schiffmann puts the quotient in the first factor; here the
subrepresentation comes first, so `ν'` and `ν''` are exchanged relative to his formulas.

This file shows that `κ` is the projection of a trivial vector bundle: when the quotients
`V i ⧸ W i` are projective (for instance over a field) it is a surjective linear map, and (over
any commutative ring) its kernel, the common fibre, is `Π_(h : a ⟶ b) Hom(V a / W a, W b)`. For
finite free `W i` and `V i ⧸ W i` with rank vectors `ν' = dim W` and `ν'' = dim V/W`, its rank is
therefore `Σ_h ν''_(s(h)) ν'_(t(h)) = Σᵢ ν'ᵢ ν''ᵢ − ⟨ν'', ν'⟩`, with `⟨-, -⟩` the Euler form
(Schiffmann (1.14)). Consequently `F_W` has dimension
`dim E_W + dim E_(V/W) + Σ_h ν''_(s(h)) ν'_(t(h))`, and is cut out of `E_V` by
`Σ_h ν'_(s(h)) ν''_(t(h))` linear conditions. The map `κ` is natural for transport along
isomorphisms of vertex families, and so for the action of `G_V`.

These are statements about points and linear subspaces: the Grassmannian and `E_(ν',ν'')` are not
constructed as schemes here.

## Main definitions

* `TauCeti.RepresentationSpace.invariant W`: the points of `E_V` stabilizing a graded subspace `W`.
* `TauCeti.RepresentationSpace.invariantRestrict W` and
  `TauCeti.RepresentationSpace.invariantQuotient W`: the points of `E_W` and of `E_(V/W)` induced by
  a point stabilizing `W`.
* `TauCeti.RepresentationSpace.invariantRestrictProdQuotient W`: Lusztig's map `κ`, the pair of the
  two.
* `TauCeti.RepresentationSpace.kerInvariantRestrictProdQuotientEquiv W`: the kernel of `κ` is
  `Π_(h : a ⟶ b) Hom(V a / W a, W b)`.

## Main results

* `TauCeti.RepresentationSpace.familyInvariant_eq_iInf_invariant`: the stabilizer of a family of
  graded subspaces is the intersection of the stabilizers `F_W` of its members.
* `TauCeti.RepresentationSpace.smul_mem_invariant_iff` and
  `TauCeti.RepresentationSpace.congr_mem_invariant_iff`: `G_V` carries `F_W` to `F_(g W)`, and
  transport along `φ : V ≃ V'` carries `F_W` to `F_(φ W)`.
* `TauCeti.RepresentationSpace.invariantRestrictProdQuotient_congr` and
  `TauCeti.RepresentationSpace.invariantRestrictProdQuotient_smul`: `κ` commutes with transport and
  with the action of `G_V`.
* `TauCeti.RepresentationSpace.invariantRestrictProdQuotient_surjective`: when every `V i ⧸ W i` is
  projective, `κ` is surjective.
* `TauCeti.RepresentationSpace.finrank_ker_invariantRestrictProdQuotient` and
  `TauCeti.RepresentationSpace.finrank_ker_invariantRestrictProdQuotient_eq_sum_sub_eulerForm`: the
  rank of `κ` is `Σ_(a, b) #(a ⟶ b) · ν''_a · ν'_b = Σᵢ ν'ᵢ ν''ᵢ − ⟨ν'', ν'⟩`.
* `TauCeti.RepresentationSpace.finrank_invariant`: the dimension of `F_W`.
* `TauCeti.RepresentationSpace.finrank_invariant_add_sum`: `F_W` has codimension
  `Σ_(a, b) #(a ⟶ b) · ν'_a · ν''_b` in `E_V`.

## References

* O. Schiffmann, *Lectures on canonical and crystal bases of Hall algebras*, arXiv:0910.4460,
  §1.3, diagrams (1.10) and (1.13), and the rank formula (1.14).
* G. Lusztig, *Quivers, perverse sheaves, and quantized enveloping algebras*, J. Amer. Math. Soc. 4
  (1991), §§1, 4.
-/

public section

namespace TauCeti

namespace RepresentationSpace

open Module Submodule Finset

universe u v w t t'

variable {k : Type u} {Q : Type v} [CommRing k] [Quiver.{w} Q]
variable {V : Q → Type t} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

/-! ### The points stabilizing a graded subspace -/

section Invariant

/-- The points of the representation space **stabilizing a graded subspace** `W` of `V`: those `x`
with `x e (W a) ⊆ W b` for every arrow `e : a ⟶ b`, that is, for which `W` is a
subrepresentation. This is the space `F_W` of Schiffmann (1.13), and the fibre over `W` of the
variety of pairs `(x, W)` of Schiffmann (1.10). -/
def invariant (W : ∀ i, Submodule k (V i)) : Submodule k (RepresentationSpace k V) :=
  familyInvariant fun _ : Unit ↦ W

@[simp]
theorem mem_invariant {W : ∀ i, Submodule k (V i)} {x : RepresentationSpace k V} :
    x ∈ invariant W ↔ ∀ (a b : Q) (e : a ⟶ b), ∀ v ∈ W a, x a b e v ∈ W b := by
  simp [invariant]

/-- The stabilizer of a single graded subspace is the stabilizer of the constant one-member family
on it. -/
theorem invariant_eq_familyInvariant (W : ∀ i, Submodule k (V i)) :
    invariant W = familyInvariant fun _ : Unit ↦ W :=
  (rfl)

/-- The points stabilizing every member of a family `W` of graded subspaces are the intersection
of the stabilizers of the members. -/
theorem familyInvariant_eq_iInf_invariant {ι : Type*} (W : ι → ∀ i, Submodule k (V i)) :
    familyInvariant W = ⨅ l, invariant (W l) := by
  ext x
  simp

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
def invariantRestrictProdQuotient :
    invariant W →ₗ[k] (RepresentationSpace k fun i ↦ W i) ×
      RepresentationSpace k fun i ↦ V i ⧸ W i :=
  (invariantRestrict W).prod (invariantQuotient W)

@[simp]
theorem invariantRestrictProdQuotient_apply (x : invariant W) :
    invariantRestrictProdQuotient W x = (invariantRestrict W x, invariantQuotient W x) :=
  (rfl)

/-- The points in the kernel of `κ` are those killing `W` and taking values in `W`. -/
theorem mem_ker_invariantRestrictProdQuotient_iff {x : invariant W} :
    x ∈ LinearMap.ker (invariantRestrictProdQuotient W) ↔
      ∀ (a b : Q) (e : a ⟶ b), (∀ v ∈ W a, x.val a b e v = 0) ∧ ∀ v, x.val a b e v ∈ W b := by
  simp only [LinearMap.mem_ker, invariantRestrictProdQuotient_apply, Prod.mk_eq_zero]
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
      LinearMap.ker (invariantRestrictProdQuotient W) where
  toFun f := ⟨⟨fun a b e ↦ (W b).subtype ∘ₗ f a b e ∘ₗ (W a).mkQ,
      mem_invariant.2 fun a b e v _ ↦ by simp⟩,
    (mem_ker_invariantRestrictProdQuotient_iff W).2 fun a b e ↦
      ⟨fun v hv ↦ by simp [(Submodule.Quotient.mk_eq_zero (W a)).2 hv], fun v ↦ by simp⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The kernel of `κ`**: a point stabilizing `W` and inducing zero on `W` and on `V / W` is the
same as a family of maps `V a / W a → W b` along the arrows `a ⟶ b`. -/
noncomputable def kerInvariantRestrictProdQuotientEquiv :
    LinearMap.ker (invariantRestrictProdQuotient W) ≃ₗ[k]
      ∀ (a b : Q) (_ : a ⟶ b), (V a ⧸ W a) →ₗ[k] W b :=
  (LinearEquiv.ofBijective (ofQuotientToSub W) ⟨fun f g hfg ↦ by
    funext a b e
    refine (W a).linearMap_qext (LinearMap.ext fun v ↦ Subtype.ext ?_)
    exact congrArg
      (fun x : LinearMap.ker (invariantRestrictProdQuotient W) ↦ x.val.val a b e v) hfg,
    fun x ↦ by
    have h := (mem_ker_invariantRestrictProdQuotient_iff W).1 x.property
    refine ⟨fun a b e ↦ (W a).liftQ ((x.val.val a b e).codRestrict (W b) (h a b e).2)
      fun v hv ↦ Subtype.ext ((h a b e).1 v hv), ?_⟩
    ext a b e v
    rfl⟩).symm

@[simp]
theorem coe_kerInvariantRestrictProdQuotientEquiv_symm_apply
    (f : ∀ (a b : Q) (_ : a ⟶ b), (V a ⧸ W a) →ₗ[k] W b) {a b : Q} (e : a ⟶ b) (v : V a) :
    ((kerInvariantRestrictProdQuotientEquiv W).symm f).val.val a b e v =
      f a b e (Submodule.Quotient.mk v) :=
  (rfl)

@[simp]
theorem coe_kerInvariantRestrictProdQuotientEquiv_apply_mk
    (x : LinearMap.ker (invariantRestrictProdQuotient W)) {a b : Q} (e : a ⟶ b) (v : V a) :
    (kerInvariantRestrictProdQuotientEquiv W x a b e (Submodule.Quotient.mk v) : V b) =
      x.val.val a b e v := by
  obtain ⟨f, rfl⟩ := (kerInvariantRestrictProdQuotientEquiv W).symm.surjective x
  rw [LinearEquiv.apply_symm_apply, coe_kerInvariantRestrictProdQuotientEquiv_symm_apply]

end Invariant

/-! ### Transport and the action of `G_V` -/

section Congr

variable {V' : Q → Type t'} [∀ i, AddCommGroup (V' i)] [∀ i, Module k (V' i)]
  (φ : ∀ i, V i ≃ₗ[k] V' i) (W : ∀ i, Submodule k (V i))

/-- **Transport**: along an isomorphism `φ : V ≃ V'` of vertex families, `congr φ x` stabilizes
the image of `W` exactly when `x` stabilizes `W`. -/
theorem congr_mem_invariant_iff {x : RepresentationSpace k V} :
    congr φ x ∈ invariant (fun i ↦ (W i).map (φ i : V i →ₗ[k] V' i)) ↔ x ∈ invariant W :=
  congr_mem_familyInvariant_iff φ fun _ : Unit ↦ W

/-- Restriction to the subrepresentation commutes with transport: restricting `congr φ x` to the
image of `W` is transporting the restriction of `x` along the restrictions of `φ` to `W`. -/
theorem invariantRestrict_congr (x : invariant W) :
    invariantRestrict (fun i ↦ (W i).map (φ i : V i →ₗ[k] V' i))
        ⟨congr φ x, (congr_mem_invariant_iff φ W).2 x.property⟩ =
      congr (fun i ↦ (φ i).submoduleMap (W i)) (invariantRestrict W x) := by
  ext a b e v
  simp [LinearEquiv.submoduleMap_symm_apply]

/-- The quotient representation commutes with transport: the quotient representation of
`congr φ x` is that of `x` transported along the isomorphisms `V i ⧸ W i ≃ V' i ⧸ φ (W i)`. -/
theorem invariantQuotient_congr (x : invariant W) :
    invariantQuotient (fun i ↦ (W i).map (φ i : V i →ₗ[k] V' i))
        ⟨congr φ x, (congr_mem_invariant_iff φ W).2 x.property⟩ =
      congr (fun i ↦ Submodule.Quotient.equiv (W i) _ (φ i) rfl) (invariantQuotient W x) := by
  ext a b e v
  simp

/-- **Naturality of `κ`** for transport along an isomorphism `φ : V ≃ V'` of vertex families. -/
theorem invariantRestrictProdQuotient_congr (x : invariant W) :
    invariantRestrictProdQuotient (fun i ↦ (W i).map (φ i : V i →ₗ[k] V' i))
        ⟨congr φ x, (congr_mem_invariant_iff φ W).2 x.property⟩ =
      Prod.map (congr fun i ↦ (φ i).submoduleMap (W i))
        (congr fun i ↦ Submodule.Quotient.equiv (W i) _ (φ i) rfl)
        (invariantRestrictProdQuotient W x) := by
  simp only [invariantRestrictProdQuotient_apply, invariantRestrict_congr, invariantQuotient_congr,
    Prod.map_apply]

open LinearMap.GeneralLinearGroup

/-- Restriction to the subrepresentation commutes with the action of `g ∈ G_V`. -/
theorem invariantRestrict_smul (g : ∀ i, LinearMap.GeneralLinearGroup k (V i)) (x : invariant W) :
    invariantRestrict (fun i ↦ (W i).map (toLinearEquiv (g i) : V i →ₗ[k] V i))
        ⟨g • x.val, (smul_mem_invariant_iff g W).2 x.property⟩ =
      congr (fun i ↦ (toLinearEquiv (g i)).submoduleMap (W i)) (invariantRestrict W x) := by
  simpa only [smul_eq_congr] using invariantRestrict_congr (fun i ↦ toLinearEquiv (g i)) W x

/-- The quotient representation commutes with the action of `g ∈ G_V`. -/
theorem invariantQuotient_smul (g : ∀ i, LinearMap.GeneralLinearGroup k (V i)) (x : invariant W) :
    invariantQuotient (fun i ↦ (W i).map (toLinearEquiv (g i) : V i →ₗ[k] V i))
        ⟨g • x.val, (smul_mem_invariant_iff g W).2 x.property⟩ =
      congr (fun i ↦ Submodule.Quotient.equiv (W i) _ (toLinearEquiv (g i)) rfl)
        (invariantQuotient W x) := by
  simpa only [smul_eq_congr] using invariantQuotient_congr (fun i ↦ toLinearEquiv (g i)) W x

/-- **`G_V`-equivariance of `κ`**: `κ (g • x)` is `κ x` transported along `g`, restricted to `W`
and induced on `V / W`. -/
theorem invariantRestrictProdQuotient_smul (g : ∀ i, LinearMap.GeneralLinearGroup k (V i))
    (x : invariant W) :
    invariantRestrictProdQuotient (fun i ↦ (W i).map (toLinearEquiv (g i) : V i →ₗ[k] V i))
        ⟨g • x.val, (smul_mem_invariant_iff g W).2 x.property⟩ =
      Prod.map (congr fun i ↦ (toLinearEquiv (g i)).submoduleMap (W i))
        (congr fun i ↦ Submodule.Quotient.equiv (W i) _ (toLinearEquiv (g i)) rfl)
        (invariantRestrictProdQuotient W x) := by
  simpa only [smul_eq_congr] using
    invariantRestrictProdQuotient_congr (fun i ↦ toLinearEquiv (g i)) W x

end Congr

/-! ### Surjectivity and dimensions -/

section Rank

variable (W : ∀ i, Submodule k (V i))

/-- **`κ` is surjective** when every quotient `V i ⧸ W i` is projective, for instance over a field:
any representations `y` on `W` and `z` on `V / W` are induced by a single point stabilizing `W`. -/
theorem invariantRestrictProdQuotient_surjective [∀ i, Module.Projective k (V i ⧸ W i)] :
    Function.Surjective (invariantRestrictProdQuotient W) := by
  rintro ⟨y, z⟩
  -- Arrow by arrow, one map `V a → V b` taking `W a` into `W b` induces `y` and `z`.
  choose x hx hy hz using fun (a b : Q) (e : a ⟶ b) ↦
    Submodule.exists_restrict_eq_and_mapQ_eq (y a b e) (z a b e)
  exact ⟨⟨x, mem_invariant.2 fun a b e v hv ↦ hx a b e hv⟩,
    Prod.ext (RepresentationSpace.ext hy) (RepresentationSpace.ext hz)⟩

variable [StrongRankCondition k] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
  [∀ i, Module.Free k (W i)] [∀ i, Module.Finite k (W i)]
  [∀ i, Module.Free k (V i ⧸ W i)] [∀ i, Module.Finite k (V i ⧸ W i)]

/-- **The rank of `κ`**: for a finite quiver and finite free `W i` and `V i ⧸ W i`, the kernel of
`κ : F_W → E_W × E_(V/W)` has rank `Σ_(a, b) #(a ⟶ b) · rank (V a / W a) · rank W b`. -/
theorem finrank_ker_invariantRestrictProdQuotient :
    finrank k (LinearMap.ker (invariantRestrictProdQuotient W)) =
      ∑ a, ∑ b, Fintype.card (a ⟶ b) * (finrank k (V a ⧸ W a) * finrank k (W b)) := by
  rw [(kerInvariantRestrictProdQuotientEquiv W).finrank_eq]
  simp [Module.finrank_pi_fintype, Module.finrank_linearMap]

/-- **The rank of `κ` through the Euler form** (Schiffmann (1.14), with `ν'` and `ν''`
exchanged): with `ν' = dim W` and `ν'' = dim V/W`, the kernel of `κ` has rank
`Σᵢ ν'ᵢ ν''ᵢ − ⟨ν'', ν'⟩`. -/
theorem finrank_ker_invariantRestrictProdQuotient_eq_sum_sub_eulerForm :
    (finrank k (LinearMap.ker (invariantRestrictProdQuotient W)) : ℤ) =
      (∑ i, (finrank k (W i) : ℤ) * finrank k (V i ⧸ W i)) -
        eulerForm Q (fun i ↦ (finrank k (V i ⧸ W i) : ℤ)) fun i ↦ (finrank k (W i) : ℤ) := by
  rw [finrank_ker_invariantRestrictProdQuotient, eulerForm_eq_sum_card]
  push_cast
  simp only [mul_comm (finrank k (W _) : ℤ), sub_sub_cancel]

/-- **The dimension of `F_W`**: for a finite quiver and finite free `W i` and `V i ⧸ W i`, `F_W`
has `finrank` `dim E_W + dim E_(V/W) + Σ_(a, b) #(a ⟶ b) · dim (V a / W a) · dim W b`. For context,
`F_W` is the fibre over `W` of Schiffmann's (1.10) variety of pairs `(x, W)`, which is not
constructed here. -/
theorem finrank_invariant :
    finrank k (invariant W) =
      finrank k (RepresentationSpace k fun i ↦ W i) +
        finrank k (RepresentationSpace k fun i ↦ V i ⧸ W i) +
          ∑ a, ∑ b, Fintype.card (a ⟶ b) * (finrank k (V a ⧸ W a) * finrank k (W b)) := by
  -- `F_W` splits as the free target of `κ` times the kernel of `κ`.
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (invariantRestrictProdQuotient W)
    LinearMap.id (invariantRestrictProdQuotient_surjective W)
  have : Module.Free k (LinearMap.ker (invariantRestrictProdQuotient W)) :=
    Module.Free.of_equiv (kerInvariantRestrictProdQuotientEquiv W).symm
  have : Module.Finite k (LinearMap.ker (invariantRestrictProdQuotient W)) :=
    Module.Finite.equiv (kerInvariantRestrictProdQuotientEquiv W).symm
  rw [(LinearMap.equivProdKerOfRightInverse (invariantRestrictProdQuotient W) s
      (LinearMap.congr_fun hs ·)).finrank_eq,
    Module.finrank_prod, Module.finrank_prod, finrank_ker_invariantRestrictProdQuotient]

/-- **The codimension of `F_W` in `E_V`**: for a finite quiver and finite free `W i` and
`V i ⧸ W i`, the points stabilizing `W` are cut out of `E_V` by
`Σ_(a, b) #(a ⟶ b) · dim W a · dim (V b / W b)` linear conditions, the off-diagonal blocks
`W a → V b / W b` that must vanish. -/
theorem finrank_invariant_add_sum :
    finrank k (invariant W) +
        ∑ a, ∑ b, Fintype.card (a ⟶ b) * (finrank k (W a) * finrank k (V b ⧸ W b)) =
      finrank k (RepresentationSpace k V) := by
  -- Each `V i` splits as `W i` times the free quotient `V i ⧸ W i`.
  have hV (i : Q) : Nonempty (V i ≃ₗ[k] (V i ⧸ W i) × W i) := by
    obtain ⟨s, hs⟩ :=
      Module.projective_lifting_property (W i).mkQ LinearMap.id (W i).mkQ_surjective
    exact ⟨(LinearMap.equivProdKerOfRightInverse (W i).mkQ s (LinearMap.congr_fun hs ·)).trans
      ((LinearEquiv.refl _ _).prodCongr (LinearEquiv.ofEq _ _ (W i).ker_mkQ))⟩
  have (i : Q) : Module.Free k (V i) := Module.Free.of_equiv (hV i).some.symm
  have (i : Q) : Module.Finite k (V i) := Module.Finite.equiv (hV i).some.symm
  have hfin (i : Q) : finrank k (V i) = finrank k (W i) + finrank k (V i ⧸ W i) := by
    rw [(hV i).some.finrank_eq, Module.finrank_prod, add_comm]
  rw [finrank_invariant, finrank_eq, finrank_eq, finrank_eq]
  simp only [hfin, ← sum_add_distrib]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  ring

end Rank

end RepresentationSpace

end TauCeti
