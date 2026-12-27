/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Subrepresentation.Comap
import TauCeti.LinearAlgebra.LinearMap.Ker

/-!
# The quotient by a subrepresentation

Mathlib's `Subrepresentation.quotient` is the representation a subrepresentation `W'` of `ρ`
induces on the quotient `W ⧸ W'`. The quotient map `Subrepresentation.mkQ` is an intertwining map
from `ρ` onto it, the analogue of `Submodule.mkQ`; it is surjective and, with the inclusion
`Subrepresentation.subtype`, forms the short exact sequence `0 → W' → W → W ⧸ W' → 0`. An
intertwining map vanishing on `W'` descends to the quotient (`Subrepresentation.liftQ`). For
subrepresentations `S ≤ T` of `ρ`, the subquotient `T ⧸ S` is `(S.comap T.subtype).quotient`; it
is irreducible when nothing lies strictly between `S` and `T`.

## The quotient by a subrepresentation with a complement

When a subrepresentation `ρ₁` has a complementary subrepresentation `ρ₂`, the quotient `W ⧸ ρ₁`
is the representation `ρ₂` carries: `Subrepresentation.quotientEquivOfIsCompl` is this
equivalence of representations. Its linear part is `Submodule.quotientEquivOfIsCompl`, and it is
equivariant because its inverse, the restriction of the quotient map to `ρ₂`, is.

This is the representation-level form of the statement that a subrepresentation with a complement
is a direct summand whose cokernel is the complement. It identifies a top graded piece
`F_0 / F_1` of a filtration of a representation with a complement of `F_1`, as for the harmonic
tensors inside the tensor powers of the orthogonal and symplectic standard representations. It sits
beside `Subrepresentation.equivProdOfIsCompl`, the splitting `ρ ≃ ρ₁ × ρ₂` along the same
complement.

## Main definitions

* `Subrepresentation.mkQ`: the quotient map onto the quotient by a subrepresentation, as an
  intertwining map.
* `Subrepresentation.liftQ`: the intertwining map induced on the quotient by one that vanishes on
  the subrepresentation.
* `Subrepresentation.quotientEquivOfIsCompl`: the quotient by a subrepresentation is equivalent to
  any complementary subrepresentation.
* `Representation.IntertwiningMap.equivOfSurjectiveOfKerEq`: two surjective intertwining maps with
  the same kernel have equivalent targets, by the first isomorphism theorem.
* `Representation.IntertwiningMap.quotientRangeCongr`: isomorphic intertwining maps have
  isomorphic cokernels.

## Main results

* `Subrepresentation.isSimpleOrder_quotient_comap_subtype_of_covBy`: if `T` covers `S`, then the
  subquotient `T ⧸ S` has no proper nonzero subrepresentation.
-/

public section

namespace Subrepresentation

variable {A G W : Type*} [Ring A] [Monoid G] [AddCommGroup W] [Module A W]
  {ρ : Representation A G W}

/-- The quotient by a subrepresentation acts on the class of a vector by the class of its image.
This is `Subrepresentation.quotient_apply_mk` for classes written with `Submodule.Quotient.mk`, the
form in which `simp` leaves them. -/
@[simp]
theorem quotient_apply_quotientMk (ρ' : Subrepresentation ρ) (g : G) (w : W) :
    ρ'.quotient g (Submodule.Quotient.mk w) = Submodule.Quotient.mk (ρ g w) :=
  -- `⟦w⟧` is `Submodule.Quotient.mk w` by definition.
  ρ'.quotient_apply_mk g w

/-- **The quotient map onto the quotient by a subrepresentation**, as an intertwining map from `ρ`
to `ρ'.quotient`: the analogue of `Submodule.mkQ`, which is the linear map underlying it. It is
equivariant because `ρ'.quotient` acts on the class of a vector by the class of its image
(`Subrepresentation.quotient_apply_mk`). -/
def mkQ (ρ' : Subrepresentation ρ) : Representation.IntertwiningMap ρ ρ'.quotient where
  toLinearMap := ρ'.toSubmodule.mkQ
  isIntertwining' g := LinearMap.ext fun w ↦ (ρ'.quotient_apply_mk g w).symm

/-- The linear map underlying the quotient map is the submodule quotient map. -/
@[simp]
lemma toLinearMap_mkQ (ρ' : Subrepresentation ρ) : ρ'.mkQ.toLinearMap = ρ'.toSubmodule.mkQ := by
  rfl

/-- The quotient map sends a vector to its class. -/
@[simp]
lemma coe_mkQ (ρ' : Subrepresentation ρ) : ⇑ρ'.mkQ = ρ'.toSubmodule.mkQ := by rfl

/-- The quotient map onto the quotient by a subrepresentation is surjective. -/
theorem mkQ_surjective (ρ' : Subrepresentation ρ) : Function.Surjective ρ'.mkQ := by
  simpa only [coe_mkQ] using ρ'.toSubmodule.mkQ_surjective

/-- The inclusion of a subrepresentation and the quotient map by it are exact: the kernel of the
quotient map is the subrepresentation. -/
theorem exact_subtype_mkQ (ρ' : Subrepresentation ρ) : Function.Exact ρ'.subtype ρ'.mkQ := by
  rw [coe_subtype, coe_mkQ]
  exact LinearMap.exact_subtype_mkQ ρ'.toSubmodule

/-- **Descent to the quotient by a subrepresentation**: an intertwining map `f` vanishing on `ρ'`
induces an intertwining map out of `ρ'.quotient`. The linear map underlying it is
`Submodule.liftQ`. -/
def liftQ {U : Type*} [AddCommGroup U] [Module A U] {σ : Representation A G U}
    (ρ' : Subrepresentation ρ) (f : ρ.IntertwiningMap σ) (h : ρ' ≤ f.ker) :
    ρ'.quotient.IntertwiningMap σ where
  toLinearMap := ρ'.toSubmodule.liftQ f.toLinearMap
    (f.ker_toSubmodule ▸ Subrepresentation.toSubmodule_le_toSubmodule.2 h)
  isIntertwining' g := by
    ext w
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, quotient_apply_quotientMk,
      Submodule.liftQ_apply, Representation.IntertwiningMap.toLinearMap_apply, f.isIntertwining]

/-- The descended map sends the class of a vector to its image. -/
@[simp]
theorem liftQ_apply_mk {U : Type*} [AddCommGroup U] [Module A U] {σ : Representation A G U}
    (ρ' : Subrepresentation ρ) (f : ρ.IntertwiningMap σ) (h : ρ' ≤ f.ker) (w : W) :
    ρ'.liftQ f h (Submodule.Quotient.mk w) = f w :=
  -- The body of `liftQ` is `Submodule.liftQ`, which computes on classes.
  (rfl)

/-- The descended map composed with the quotient map is the original map. -/
@[simp]
theorem liftQ_comp_mkQ {U : Type*} [AddCommGroup U] [Module A U] {σ : Representation A G U}
    (ρ' : Subrepresentation ρ) (f : ρ.IntertwiningMap σ) (h : ρ' ≤ f.ker) :
    (ρ'.liftQ f h).comp ρ'.mkQ = f :=
  DFunLike.ext _ _ fun w ↦ by
    rw [Representation.IntertwiningMap.comp_apply, coe_mkQ, Submodule.mkQ_apply, liftQ_apply_mk]

/-- **Consecutive subrepresentations have an irreducible subquotient.** If `T` covers `S` in the
lattice of subrepresentations, then `T ⧸ S` is nonzero without proper nonzero subrepresentations.
Over a field the conclusion is `Representation.IsIrreducible`. -/
theorem isSimpleOrder_quotient_comap_subtype_of_covBy {S T : Subrepresentation ρ} (h : S ⋖ T) :
    IsSimpleOrder (Subrepresentation (S.comap T.subtype).quotient) := by
  let q := (S.comap T.subtype).mkQ
  have hq (x : T.toSubmodule) : q x = 0 ↔ (x : W) ∈ S := by
    rw [coe_mkQ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_toSubmodule, mem_comap,
      coe_subtype]
  obtain ⟨x, hxT, hxS⟩ := exists_mem_notMem_of_lt h.lt
  have : Nontrivial (T.toSubmodule ⧸ (S.comap T.subtype).toSubmodule) :=
    ⟨q ⟨x, hxT⟩, 0, fun h0 ↦ hxS ((hq _).1 h0)⟩
  refine ⟨fun U ↦ ?_⟩
  -- `R` is the inverse image of `U` in `T`, a subrepresentation between `S` and `T`.
  let R := (T.subtype.comp (U.comap q).subtype).range
  have hR (y : T.toSubmodule) : (y : W) ∈ R ↔ q y ∈ U := by
    rw [Representation.IntertwiningMap.mem_range]
    refine ⟨?_, fun hy ↦ ⟨⟨y, mem_comap.2 hy⟩, by simp⟩⟩
    rintro ⟨z, hz⟩
    obtain rfl : (z : T.toSubmodule) = y := Subtype.ext (by simpa using hz)
    exact mem_comap.1 z.property
  have hSR : S ≤ R := fun s hs ↦
    (hR ⟨s, h.le hs⟩).2 ((hq ⟨s, h.le hs⟩).2 hs ▸ U.toSubmodule.zero_mem)
  have hRT : R ≤ T := by
    rintro _ ⟨z, rfl⟩
    simp
  refine (h.eq_or_eq hSR hRT).imp (fun hRS ↦ eq_bot_iff.2 fun u hu ↦ ?_)
    fun hRT ↦ eq_top_iff.2 fun u _ ↦ ?_
  · obtain ⟨y, rfl⟩ := (S.comap T.subtype).mkQ_surjective u
    exact mem_bot.2 ((hq y).2 (hRS ▸ (hR y).2 hu))
  · obtain ⟨y, rfl⟩ := (S.comap T.subtype).mkQ_surjective u
    exact (hR y).1 (hRT.symm ▸ y.property)

/-- **The quotient by a subrepresentation is equivalent to any complement of it.** If `ρ₁` and
`ρ₂` are complementary subrepresentations of `ρ`, the representation `ρ₁.quotient` on `W ⧸ ρ₁` is
equivalent to the representation `ρ₂` carries. The linear isomorphism is
`Submodule.quotientEquivOfIsCompl`, whose inverse is the quotient map restricted to `ρ₂`. -/
noncomputable def quotientEquivOfIsCompl {ρ₁ ρ₂ : Subrepresentation ρ} (h : IsCompl ρ₁ ρ₂) :
    ρ₁.quotient.Equiv ρ₂.toRepresentation :=
  (Representation.Equiv.mk
    (Submodule.quotientEquivOfIsCompl ρ₁.toSubmodule ρ₂.toSubmodule
      (isCompl_toSubmodule.mpr h)).symm
    fun _ => LinearMap.ext fun _ => rfl).symm

/-- The equivalence is the linear isomorphism `Submodule.quotientEquivOfIsCompl` of the carriers:
it sends the class of a vector to its component along `ρ₂`. -/
@[simp]
theorem quotientEquivOfIsCompl_apply {ρ₁ ρ₂ : Subrepresentation ρ} (h : IsCompl ρ₁ ρ₂)
    (x : W ⧸ ρ₁.toSubmodule) :
    quotientEquivOfIsCompl h x =
      Submodule.quotientEquivOfIsCompl ρ₁.toSubmodule ρ₂.toSubmodule
        (isCompl_toSubmodule.mpr h) x :=
  -- `(rfl)`, not `rfl`: the body of `quotientEquivOfIsCompl` is not `@[expose]`d, so this must not
  -- be inferred `@[defeq]`.
  (rfl)

/-- The inverse of the equivalence sends a vector of `ρ₂` to its class in the quotient. -/
@[simp]
theorem quotientEquivOfIsCompl_symm_apply {ρ₁ ρ₂ : Subrepresentation ρ} (h : IsCompl ρ₁ ρ₂)
    (v : ρ₂.toSubmodule) :
    (quotientEquivOfIsCompl h).symm v = Submodule.Quotient.mk (v : W) :=
  -- `(rfl)`, not `rfl`: the body of `quotientEquivOfIsCompl` is not `@[expose]`d, so this must not
  -- be inferred `@[defeq]`.
  (rfl)

/-- The class of a vector of `ρ₂` goes back to that vector. -/
theorem quotientEquivOfIsCompl_apply_mk_right {ρ₁ ρ₂ : Subrepresentation ρ} (h : IsCompl ρ₁ ρ₂)
    (v : ρ₂.toSubmodule) :
    quotientEquivOfIsCompl h (Submodule.Quotient.mk (v : W)) = v := by
  rw [← quotientEquivOfIsCompl_symm_apply h, Representation.Equiv.apply_symm_apply]

/-- A vector differs from the component along `ρ₂` of its class by a vector of `ρ₁`. -/
theorem sub_quotientEquivOfIsCompl_apply_mk_mem {ρ₁ ρ₂ : Subrepresentation ρ} (h : IsCompl ρ₁ ρ₂)
    (x : W) :
    x - (quotientEquivOfIsCompl h (Submodule.Quotient.mk x) : W) ∈ ρ₁ := by
  rw [← mem_toSubmodule, ← Submodule.Quotient.eq, ← quotientEquivOfIsCompl_symm_apply h,
    Representation.Equiv.symm_apply_apply]

end Subrepresentation

namespace Representation.IntertwiningMap

variable {A G V W W' : Type*} [Ring A] [Monoid G] [AddCommGroup V] [Module A V]
  [AddCommGroup W] [Module A W] [AddCommGroup W'] [Module A W'] {ρ : Representation A G V}
  {σ : Representation A G W} {τ : Representation A G W'}

/-- **Surjective intertwining maps with the same kernel have equivalent targets.** For surjective
`f : ρ → σ` and `g : ρ → τ` with `ker f = ker g`, the map `f v ↦ g v` is an equivalence of
representations: its linear part is `LinearMap.equivOfSurjectiveOfKerEq`, both targets being the
quotient of `ρ` by the common kernel. -/
noncomputable def equivOfSurjectiveOfKerEq (f : ρ.IntertwiningMap σ) (g : ρ.IntertwiningMap τ)
    (hf : Function.Surjective f) (hg : Function.Surjective g) (h : f.ker = g.ker) : σ.Equiv τ :=
  Representation.Equiv.mk (f.toLinearMap.equivOfSurjectiveOfKerEq g.toLinearMap hf hg
      (congrArg Subrepresentation.toSubmodule h)) fun x ↦ LinearMap.ext fun w ↦ by
    obtain ⟨v, rfl⟩ := hf w
    have he (v : V) := LinearMap.equivOfSurjectiveOfKerEq_apply f.toLinearMap g.toLinearMap hf hg
      (congrArg Subrepresentation.toSubmodule h) v
    simp only [IntertwiningMap.toLinearMap_apply] at he
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [← f.isIntertwining, he, he, g.isIntertwining]

/-- The equivalence `equivOfSurjectiveOfKerEq f g hf hg h` sends `f v` to `g v`. -/
@[simp]
theorem equivOfSurjectiveOfKerEq_apply (f : ρ.IntertwiningMap σ) (g : ρ.IntertwiningMap τ)
    (hf : Function.Surjective f) (hg : Function.Surjective g) (h : f.ker = g.ker) (v : V) :
    equivOfSurjectiveOfKerEq f g hf hg h (f v) = g v :=
  -- The underlying linear equivalence is `LinearMap.equivOfSurjectiveOfKerEq`.
  LinearMap.equivOfSurjectiveOfKerEq_apply f.toLinearMap g.toLinearMap hf hg
    (congrArg Subrepresentation.toSubmodule h) v

/-- The inverse of `equivOfSurjectiveOfKerEq f g hf hg h` sends `g v` to `f v`. -/
@[simp]
theorem equivOfSurjectiveOfKerEq_symm_apply (f : ρ.IntertwiningMap σ) (g : ρ.IntertwiningMap τ)
    (hf : Function.Surjective f) (hg : Function.Surjective g) (h : f.ker = g.ker) (v : V) :
    (equivOfSurjectiveOfKerEq f g hf hg h).symm (g v) = f v := by
  rw [← equivOfSurjectiveOfKerEq_apply f g hf hg h v, Equiv.symm_apply_apply]

variable {V' : Type*} [AddCommGroup V'] [Module A V'] {ρ' : Representation A G V'}

/-- **Isomorphic intertwining maps have isomorphic cokernels.** An isomorphism `(e₁, e₂)` between
two intertwining maps `f` and `f'` induces an isomorphism between the quotients of their targets by
their ranges. -/
noncomputable def quotientRangeCongr (f : ρ.IntertwiningMap σ) (f' : ρ'.IntertwiningMap τ)
    (e₁ : ρ.Equiv ρ') (e₂ : σ.Equiv τ) (h : ∀ v, e₂ (f v) = f' (e₁ v)) :
    f.range.quotient.Equiv f'.range.quotient :=
  .mk (Submodule.Quotient.equiv _ _ e₂.toLinearEquiv <| by
      have h' : e₂.toLinearEquiv ∘ₗ f.toLinearMap = f'.toLinearMap ∘ₗ e₁.toLinearEquiv :=
        LinearMap.ext h
      rw [range_toSubmodule, range_toSubmodule, ← LinearMap.range_comp, h',
        LinearMap.range_comp_of_range_eq_top _ e₁.toLinearEquiv.range]) fun g ↦ by
    ext w
    simp [IntertwiningMap.isIntertwining]

/-- The isomorphism of cokernels induced by an isomorphism of intertwining maps, on classes. -/
@[simp]
theorem quotientRangeCongr_mk (f : ρ.IntertwiningMap σ) (f' : ρ'.IntertwiningMap τ)
    (e₁ : ρ.Equiv ρ') (e₂ : σ.Equiv τ) (h : ∀ v, e₂ (f v) = f' (e₁ v)) (w : W) :
    quotientRangeCongr f f' e₁ e₂ h (Submodule.Quotient.mk w) = Submodule.Quotient.mk (e₂ w) :=
  -- `quotientRangeCongr` is `Submodule.Quotient.equiv`, which computes on classes.
  (rfl)

/-- The inverse of the isomorphism of cokernels induced by an isomorphism of intertwining maps, on
classes. -/
@[simp]
theorem quotientRangeCongr_symm_mk (f : ρ.IntertwiningMap σ) (f' : ρ'.IntertwiningMap τ)
    (e₁ : ρ.Equiv ρ') (e₂ : σ.Equiv τ) (h : ∀ v, e₂ (f v) = f' (e₁ v)) (w : W') :
    (quotientRangeCongr f f' e₁ e₂ h).symm (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk (e₂.symm w) := by
  rw [← e₂.apply_symm_apply w, ← quotientRangeCongr_mk f f' e₁ e₂ h, Equiv.symm_apply_apply,
    e₂.apply_symm_apply]

end Representation.IntertwiningMap
