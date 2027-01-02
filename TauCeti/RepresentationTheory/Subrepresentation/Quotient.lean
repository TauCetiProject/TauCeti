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
is irreducible when `T` covers `S`, that is, when `S < T` and nothing lies strictly between them.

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
* `Subrepresentation.liftQ`: the map on the quotient induced by an intertwining map that vanishes on
  the subrepresentation. It is the only such map (`Subrepresentation.liftQ_unique`).
* `Subrepresentation.comapMkQOrderIso`: the correspondence between the subrepresentations of the
  quotient and those that contain the given subrepresentation.
* `Subrepresentation.quotientEquivOfIsCompl`: the quotient by a subrepresentation is equivalent to
  any complementary subrepresentation.
* `Representation.IntertwiningMap.equivOfSurjectiveOfKerEq`: two surjective intertwining maps with
  the same kernel have equivalent targets, by the first isomorphism theorem.
* `Representation.IntertwiningMap.quotientRangeCongr`: isomorphic intertwining maps have
  isomorphic cokernels.

## Main results

* `Subrepresentation.ker_mkQ`: the kernel of the quotient map is the subrepresentation.
* `Subrepresentation.isSimpleOrder_quotient_iff_isCoatom`: over any ring, the quotient has exactly
  two subrepresentations if and only if the subrepresentation is a coatom.
* `Subrepresentation.mkQ_comap_subtype_eq_zero_iff`: a vector of `T` has zero class in the
  subquotient `T ⧸ (S ⊓ T)` exactly when it lies in `S`.
* `Subrepresentation.isSimpleOrder_quotient_comap_subtype_of_covBy`: if `T` covers `S`, then the
  subquotient `T ⧸ S` is nonzero and has no proper nonzero subrepresentation.
* `Subrepresentation.quotient_hom_ext`: maps out of a quotient are determined by their composites
  with the quotient map.
* `Subrepresentation.ker_le_ker_quotient`: elements acting trivially also act trivially on each
  quotient.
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

/-- The kernel of the quotient map by a subrepresentation is the subrepresentation. -/
@[simp]
theorem ker_mkQ (ρ' : Subrepresentation ρ) : ρ'.mkQ.ker = ρ' :=
  SetLike.ext fun w ↦ (Representation.IntertwiningMap.mem_ker _ _ ρ'.mkQ w).trans <| by
    rw [coe_mkQ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_toSubmodule]

/-- **The correspondence theorem for subrepresentations**: taking inverse images is an order
isomorphism from the subrepresentations of the quotient by `ρ'` to the subrepresentations that
contain `ρ'`. This is the analogue of `Submodule.comapMkQRelIso`. -/
def comapMkQOrderIso (ρ' : Subrepresentation ρ) :
    Subrepresentation ρ'.quotient ≃o Set.Ici ρ' where
  toFun T := ⟨T.comap ρ'.mkQ, fun w hw ↦ mem_comap.mpr <| by
    rw [coe_mkQ, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hw]
    exact T.toSubmodule.zero_mem⟩
  invFun T :=
    { toSubmodule := T.val.toSubmodule.map ρ'.toSubmodule.mkQ
      apply_mem_toSubmodule := by
        rintro g _ ⟨w, hw, rfl⟩
        exact ⟨ρ g w, T.val.apply_mem_toSubmodule g hw, (ρ'.quotient_apply_mk g w).symm⟩ }
  left_inv T := toSubmodule_injective <| by
    simp only [toSubmodule_comap, toLinearMap_mkQ]
    exact Submodule.map_comap_eq_of_surjective ρ'.toSubmodule.mkQ_surjective _
  right_inv T := Subtype.ext <| toSubmodule_injective <| by
    simp only [toSubmodule_comap, toLinearMap_mkQ, Submodule.comap_map_mkQ]
    exact sup_eq_right.mpr T.property
  map_rel_iff' {S T} := by
    refine ⟨fun h ↦ ρ'.mkQ_surjective.forall.mpr fun w hw ↦ ?_, fun h ↦ comap_mono _ h⟩
    exact mem_comap.mp (h (mem_comap.mpr hw))

/-- The correspondence sends a subrepresentation of the quotient to its inverse image. -/
@[simp]
theorem coe_comapMkQOrderIso_apply (ρ' : Subrepresentation ρ)
    (T : Subrepresentation ρ'.quotient) :
    (ρ'.comapMkQOrderIso T : Subrepresentation ρ) = T.comap ρ'.mkQ :=
  (rfl)

/-- The class of a vector lies in the subrepresentation of the quotient that corresponds to `T`
exactly when the vector lies in `T`. -/
@[simp]
theorem mk_mem_comapMkQOrderIso_symm_iff (ρ' : Subrepresentation ρ) (T : Set.Ici ρ') {w : W} :
    (Submodule.Quotient.mk w : W ⧸ ρ'.toSubmodule) ∈ ρ'.comapMkQOrderIso.symm T ↔ w ∈ T.val := by
  conv_rhs => rw [← ρ'.comapMkQOrderIso.apply_symm_apply T, coe_comapMkQOrderIso_apply, mem_comap,
    coe_mkQ, Submodule.mkQ_apply]

/-- **The quotient by a subrepresentation is simple exactly when the subrepresentation is maximal**,
that is, a coatom of the lattice of subrepresentations. Over a field, the left side is
`Representation.IsIrreducible σ.quotient` by definition. This is the counterpart for quotients of
`Representation.isIrreducible_toRepresentation_of_isAtom`, and the analogue for representations of
`isSimpleModule_iff_isCoatom`. -/
theorem isSimpleOrder_quotient_iff_isCoatom {σ : Subrepresentation ρ} :
    IsSimpleOrder (Subrepresentation σ.quotient) ↔ IsCoatom σ :=
  σ.comapMkQOrderIso.isSimpleOrder_iff.trans Set.isSimpleOrder_Ici_iff_isCoatom

section liftQ

variable {W₂ : Type*} [AddCommGroup W₂] [Module A W₂] {σ : Representation A G W₂}
  (ρ' : Subrepresentation ρ) (f : ρ.IntertwiningMap σ)
  (h : ρ'.toSubmodule ≤ LinearMap.ker f.toLinearMap)

/-- **The intertwining map on the quotient by a subrepresentation** `ρ'` induced by an intertwining
map `f` that vanishes on `ρ'`: the analogue of `Submodule.liftQ`, which is the linear map underlying
it. -/
def liftQ : ρ'.quotient.IntertwiningMap σ where
  toLinearMap := ρ'.toSubmodule.liftQ f.toLinearMap h
  isIntertwining' g := Submodule.linearMap_qext _ <| LinearMap.ext fun w ↦ by
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, quotient_apply_quotientMk,
      Submodule.liftQ_apply,
      Representation.IntertwiningMap.toLinearMap_apply, f.isIntertwining]

/-- The linear map underlying `Subrepresentation.liftQ` is `Submodule.liftQ`. -/
@[simp]
lemma toLinearMap_liftQ :
    (ρ'.liftQ f h).toLinearMap = ρ'.toSubmodule.liftQ f.toLinearMap h := by
  rfl

/-- The induced map sends the class of a vector to the image of the vector. -/
@[simp]
lemma liftQ_mk (w : W) : ρ'.liftQ f h (Submodule.Quotient.mk w) = f w := by
  rfl

/-- The induced map composed with the quotient map is the original map. -/
@[simp]
lemma liftQ_comp_mkQ : (ρ'.liftQ f h).comp ρ'.mkQ = f :=
  Representation.IntertwiningMap.ext <| LinearMap.ext fun w ↦ ρ'.liftQ_mk f h w

/-- The map induced on the quotient by a surjective intertwining map is surjective. -/
theorem liftQ_surjective (hf : Function.Surjective f) : Function.Surjective (ρ'.liftQ f h) :=
  fun w ↦ (hf w).imp' Submodule.Quotient.mk fun v hv ↦ (ρ'.liftQ_mk f h v).trans hv

/-- Two intertwining maps out of the quotient by a subrepresentation are equal if their composites
with the quotient map are equal: the analogue of `Submodule.linearMap_qext`. -/
@[ext]
theorem quotient_hom_ext {g₁ g₂ : ρ'.quotient.IntertwiningMap σ}
    (hg : g₁.comp ρ'.mkQ = g₂.comp ρ'.mkQ) : g₁ = g₂ :=
  Representation.IntertwiningMap.ext <| Submodule.linearMap_qext _ <|
    congrArg Representation.IntertwiningMap.toLinearMap hg

/-- `Subrepresentation.liftQ` is the only map on the quotient whose composite with the quotient map
is the original map. -/
theorem liftQ_unique (g : ρ'.quotient.IntertwiningMap σ) (hg : g.comp ρ'.mkQ = f) :
    g = ρ'.liftQ f h :=
  quotient_hom_ext ρ' (hg.trans (liftQ_comp_mkQ ρ' f h).symm)

end liftQ

/-- The class in the subquotient `T ⧸ (S ⊓ T)` of a vector of `T` is zero exactly when the vector
lies in `S`. -/
theorem mkQ_comap_subtype_eq_zero_iff {S T : Subrepresentation ρ} (x : T.toSubmodule) :
    (S.comap T.subtype).mkQ x = 0 ↔ (x : W) ∈ S := by
  rw [coe_mkQ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_toSubmodule, mem_comap,
    coe_subtype]

/-- **Consecutive subrepresentations have an irreducible subquotient.** If `T` covers `S` in the
lattice of subrepresentations, then `T ⧸ S` is nonzero without proper nonzero subrepresentations.
Over a field the conclusion is `Representation.IsIrreducible`. -/
theorem isSimpleOrder_quotient_comap_subtype_of_covBy {S T : Subrepresentation ρ} (h : S ⋖ T) :
    IsSimpleOrder (Subrepresentation (S.comap T.subtype).quotient) := by
  let q := (S.comap T.subtype).mkQ
  have hq (x : T.toSubmodule) : q x = 0 ↔ (x : W) ∈ S := mkQ_comap_subtype_eq_zero_iff x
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

namespace Subrepresentation

variable {A G W : Type*} [Ring A] [Group G] [AddCommGroup W] [Module A W]
  {ρ : Representation A G W}

/-- An element that acts trivially on a representation acts trivially on each quotient of it. -/
theorem ker_le_ker_quotient (ρ' : Subrepresentation ρ) : ρ.ker ≤ ρ'.quotient.ker := fun g hg ↦
  MonoidHom.mem_ker.2 <| Submodule.linearMap_qext _ <| LinearMap.ext fun w ↦ by
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, quotient_apply_quotientMk,
      MonoidHom.mem_ker.1 hg, one_apply_eq_self]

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
