/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Associated.Map

/-!
# Associated bundles of trivial actions

If `G` acts trivially on `F`, the class `[p, v]` in the associated bundle `P ×_G F` of a principal
`G`-bundle `P → B` does not depend on the frame `p`: `[p • g, v] = [p, g • v] = [p, v]`. So
`[p, v] ↦ (b, v)` is a well-defined bijection of `P ×_G F` with the product `B × F`, and it is a
homeomorphism (`TauCeti.AssociatedBundle.prodHomeomorphOfTrivial`) over `B`
(`TauCeti.AssociatedBundle.proj_prodHomeomorphOfTrivial_symm`), even though `P` itself need
not be trivial. In every preferred chart the coordinate of `[p, v]` is `v`
(`TauCeti.AssociatedBundle.trivializationAt_mk_snd_of_trivial`). An equivariant map between two
spaces with trivial actions induces the product map `id × f` under these homeomorphisms
(`TauCeti.AssociatedBundle.prodHomeomorphOfTrivial_totalSpaceMap`).

For instance, the Borel construction `ET ×_T F` of a space `F` with trivial action of a group `T`
is the product `BT × F`.

## References

* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 4, §5.
-/

public section

noncomputable section

open Bundle Topology

namespace TauCeti.AssociatedBundle

variable {G B F : Type*} [TopologicalSpace B] [Group G] [TopologicalSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]
  (hF : ∀ (g : G) (v : F), g • v = v)

include hF

/-- For a trivial action, the classes `[p, v]` over `b` do not depend on the frame `p`. -/
theorem mk_eq_mk_of_trivial {b : B} (p q : P b) (v : F) : mk G p v = mk G q v :=
  mk_eq_mk_iff.2 (hF _ v).symm

/-- For a trivial action, the coordinate of `[p, v]` in every preferred chart whose base set
contains its base point is `v`. -/
theorem trivializationAt_mk_snd_of_trivial {b' b : B}
    (hb : b ∈ (trivializationAt G P b').baseSet) (p : P b) (v : F) :
    (trivializationAt F (AssociatedBundle G P F) b' ⟨b, mk G p v⟩).2 = v := by
  rw [trivializationAt_mk_snd hb, hF]

variable (P) in
/-- **An associated bundle of a trivial action is a product.** If `G` acts trivially on `F`, then
`[p, v] ↦ (b, v)` is a homeomorphism from the total space of `P ×_G F` onto `B × F`. Its inverse
sends `(b, v)` to `[p, v]` for any frame `p` over `b`. -/
def prodHomeomorphOfTrivial : TotalSpace F (AssociatedBundle G P F) ≃ₜ B × F where
  toFun z := (z.proj, (trivializationAt F (AssociatedBundle G P F) z.proj z).2)
  invFun x := ⟨x.1, mk G ((FiberBundle.homeomorphAt G P x.1).symm 1) x.2⟩
  left_inv := by
    rintro ⟨b, w⟩
    obtain ⟨p, v, rfl⟩ := exists_mk w
    simp only [trivializationAt_mk_snd_of_trivial hF (mem_baseSet_trivializationAt G P b),
      mk_eq_mk_of_trivial hF _ p]
  right_inv := by
    rintro ⟨b, v⟩
    simp only [trivializationAt_mk_snd_of_trivial hF (mem_baseSet_trivializationAt G P b)]
  continuous_toFun := by
    rw [(isOpenQuotientMap_totalSpaceMk_mk G P F).isQuotientMap.continuous_iff]
    refine ((FiberBundle.continuous_proj G P).comp continuous_fst).prodMk continuous_snd |>.congr ?_
    rintro ⟨⟨b, p⟩, v⟩
    simp only [Function.comp_apply,
      trivializationAt_mk_snd_of_trivial hF (mem_baseSet_trivializationAt G P b)]
  continuous_invFun := by
    refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
    set e := trivializationAt G P x₀.1
    refine (FiberBundle.continuousAt_totalSpace F _).2 ⟨continuous_fst.continuousAt, ?_⟩
    refine continuous_snd.continuousAt.congr_of_eventuallyEq ?_
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt G P x₀.1))] with x hx
    exact trivializationAt_mk_snd_of_trivial hF hx _ _

/-- The homeomorphism of an associated bundle of a trivial action with the product sends `[p, v]`
over `b` to `(b, v)`. -/
@[simp]
theorem prodHomeomorphOfTrivial_mk {b : B} (p : P b) (v : F) :
    prodHomeomorphOfTrivial P hF ⟨b, mk G p v⟩ = (b, v) :=
  Prod.ext rfl (trivializationAt_mk_snd_of_trivial hF (mem_baseSet_trivializationAt G P b) p v)

/-- The inverse of the homeomorphism of an associated bundle of a trivial action with the product
sends `(b, v)` to `[p, v]`, for every frame `p` over `b`. -/
theorem prodHomeomorphOfTrivial_symm_apply {b : B} (p : P b) (v : F) :
    (prodHomeomorphOfTrivial P hF).symm (b, v) = ⟨b, mk G p v⟩ :=
  (prodHomeomorphOfTrivial P hF).symm_apply_eq.2 (prodHomeomorphOfTrivial_mk hF p v).symm

/-- The first component of the homeomorphism with the product is the bundle projection. -/
@[simp]
theorem fst_prodHomeomorphOfTrivial (z : TotalSpace F (AssociatedBundle G P F)) :
    (prodHomeomorphOfTrivial P hF z).1 = z.proj :=
  (rfl)

/-- The inverse of the homeomorphism with the product sends `(b, v)` to a point over `b`. -/
@[simp]
theorem proj_prodHomeomorphOfTrivial_symm (x : B × F) :
    ((prodHomeomorphOfTrivial P hF).symm x).proj = x.1 :=
  (rfl)

/-- **Naturality of the product homeomorphism.** An equivariant map `f : F → F'` between spaces on
which `G` acts trivially induces, under the homeomorphisms of the associated bundles with the
products `B × F` and `B × F'`, the product map `(b, v) ↦ (b, f v)`. -/
theorem prodHomeomorphOfTrivial_totalSpaceMap {F' : Type*} [TopologicalSpace F'] [MulAction G F']
    [ContinuousSMul G F'] (hF' : ∀ (g : G) (v : F'), g • v = v) (f : F →[G] F')
    (z : TotalSpace F (AssociatedBundle G P F)) :
    prodHomeomorphOfTrivial P hF' (totalSpaceMap f z) =
      Prod.map id f (prodHomeomorphOfTrivial P hF z) := by
  obtain ⟨b, w⟩ := z
  obtain ⟨p, v, rfl⟩ := exists_mk w
  simp [prodHomeomorphOfTrivial_mk]

end TauCeti.AssociatedBundle
