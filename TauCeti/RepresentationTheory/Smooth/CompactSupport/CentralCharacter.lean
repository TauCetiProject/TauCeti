/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.CentralCharacter
public import TauCeti.RepresentationTheory.Smooth.CompactSupport
public import TauCeti.Topology.Algebra.Group.LocallyConstant.Quotient
public import TauCeti.Topology.Algebra.Group.SmoothCharacter
import TauCeti.RepresentationTheory.LinearCharacter.Basic
import TauCeti.RepresentationTheory.Smooth.CompactInduction

/-!
# Test functions with a central character

Let `Z` be a subgroup of a topological group `G`, for instance the centre or a closed subgroup of
it, and let `χ : Z →* Aˣ` be a character with values in a commutative semiring `A`. This file
studies the space of locally constant functions `f : G → A` with

`f (g z) = χ(z) f(g)` for all `z ∈ Z`

and with compact support modulo `Z`, that is, such that the image of the support of `f` in `G ⧸ Z`
is compact. If `Z` is closed and not compact, then only the zero function among them has compact
support. For a representation of `G` with central character `ω`, the functions for `χ = ω⁻¹` are
the test functions on `G` that act on the representation by integration over `G ⧸ Z`. Matrix
coefficients of supercuspidal representations are examples.

The group `G` acts on this space by left translation, and the action is smooth: a function in it is
invariant under left translation by an open subgroup. This is the uniform local constancy of
functions in a compactly induced representation, `f ↦ (g ↦ f(g⁻¹))` being a map to the compact
induction of `χ⁻¹` from `Z`.

## Main definitions

* `LocallyConstant.compactlySupportedMod χ`: the test functions with central character `χ`.
* `LocallyConstant.compactlySupportedMod.toQuotient`: for the trivial character, the test functions
  are the test functions on `G ⧸ Z`.
* `LocallyConstant.compactlySupportedMod.mulCharacter`: multiplication by a smooth character of `G`.
* `LocallyConstant.compactlySupportedMod.orbitalIntegrand g hg`: if `Z` is the centre, the test
  function `x ↦ f(x⁻¹ g x)` on `G ⧸ Z`, whose integral is the orbital integral of `f` at `g`.
* `TauCeti.compactlySupportedModRep χ`: the action of `G` by left translation.

## Main results

* `LocallyConstant.mem_compactlySupportedMod_of_support_subset_mul`: a function with central
  character `χ` and support in `C Z`, for `C` compact, has compact support modulo `Z`.
* `QuotientGroup.tendsto_mk_conj_of_tendsto_prod`, `QuotientGroup.tendsto_mk_conj_inv`,
  `QuotientGroup.tendsto_mk_conj_of_compactSpace`: when the conjugates `x⁻¹ g x` tend to infinity
  modulo a subgroup as `x` does.
* `TauCeti.isSmooth_compactlySupportedModRep`: left translation is a smooth representation.
* `TauCeti.toQuotient_compactlySupportedModRep`, `TauCeti.compactlySupportedModRep_mulCharacter`:
  the compatibility of left translation with the two maps above.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §2.5 and §10.1.
* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer, 1970, §16.
-/

public section

open Function Set TauCeti
open scoped Pointwise Topology

variable {A G : Type*} [CommSemiring A] [Group G] [TopologicalSpace G] {Z : Subgroup G}
  {χ χ' : Z →* Aˣ}

/-- The support of a locally constant function with a central character has clopen image in
`G ⧸ Z`. -/
theorem TauCeti.HasCentralCharacter.isClopen_image_support {f : LocallyConstant G A}
    (hf : HasCentralCharacter Z χ f) : IsClopen (((↑) : G → G ⧸ Z) '' support f) := by
  rw [← (QuotientGroup.isQuotientMap_mk Z).isClopen_preimage]
  convert f.isClopen_support using 1
  refine (subset_preimage_image _ _).antisymm' ?_
  rintro g ⟨x, hx, hxg⟩
  simpa using (hf.apply_mul_eq_zero_iff ⟨_, QuotientGroup.eq.1 hxg⟩ x).not.2 hx

/-! ### Conjugation near infinity -/

section Conjugation

open Filter

variable {G : Type*} [Group G] [TopologicalSpace G] {N : Subgroup G} {g : G}

/-- If `G ⧸ N` is compact, then `x⁻¹ g x` tends to infinity in `G ⧸ N` when `x` does, for every `g`:
nothing tends to infinity in a compact space. -/
theorem QuotientGroup.tendsto_mk_conj_of_compactSpace [CompactSpace (G ⧸ N)] (g : G) :
    Tendsto (fun x : G ↦ ((x⁻¹ * g * x : G) : G ⧸ N))
      (comap ((↑) : G → G ⧸ N) (cocompact (G ⧸ N))) (cocompact (G ⧸ N)) := by
  simp

/-- If `x⁻¹ h x` tends to infinity in `G ⧸ N` when `h` tends to `g` and `x` tends to infinity in
`G ⧸ N`, then `x⁻¹ g x` tends to infinity when `x` does. -/
theorem QuotientGroup.tendsto_mk_conj_of_tendsto_prod
    (hg : Tendsto (fun p : G × G ↦ ((p.2⁻¹ * p.1 * p.2 : G) : G ⧸ N))
      (𝓝 g ×ˢ comap (↑) (cocompact (G ⧸ N))) (cocompact (G ⧸ N))) :
    Tendsto (fun x : G ↦ ((x⁻¹ * g * x : G) : G ⧸ N))
      (comap ((↑) : G → G ⧸ N) (cocompact (G ⧸ N))) (cocompact (G ⧸ N)) :=
  hg.comp (tendsto_const_nhds.prodMk tendsto_id)

/-- If `x⁻¹ h x` tends to infinity in `G ⧸ N` when `h` tends to `g` and `x` tends to infinity in
`G ⧸ N`, then the same holds for `g⁻¹` in place of `g`. -/
theorem QuotientGroup.tendsto_mk_conj_inv [N.Normal] [IsTopologicalGroup G]
    (hg : Tendsto (fun p : G × G ↦ ((p.2⁻¹ * p.1 * p.2 : G) : G ⧸ N))
      (𝓝 g ×ˢ comap (↑) (cocompact (G ⧸ N))) (cocompact (G ⧸ N))) :
    Tendsto (fun p : G × G ↦ ((p.2⁻¹ * p.1 * p.2 : G) : G ⧸ N))
      (𝓝 g⁻¹ ×ˢ comap (↑) (cocompact (G ⧸ N))) (cocompact (G ⧸ N)) := by
  have h : Tendsto (fun h : G ↦ h⁻¹) (𝓝 g⁻¹) (𝓝 g) := by
    simpa using (continuous_inv (G := G)).tendsto g⁻¹
  refine ((Homeomorph.inv (G ⧸ N)).isClosedEmbedding.tendsto_cocompact.comp
    (hg.comp (h.prodMap tendsto_id))).congr fun p ↦ ?_
  simp [mul_assoc]

end Conjugation

namespace LocallyConstant

variable (χ) in
/-- **Test functions with central character `χ`**: the locally constant functions `f : G → A` with
`f (g z) = χ(z) f(g)` for `z ∈ Z` whose support has compact image in `G ⧸ Z`. -/
def compactlySupportedMod : Submodule A (LocallyConstant G A) where
  carrier := {f | HasCentralCharacter Z χ f ∧ IsCompact (((↑) : G → G ⧸ Z) '' support f)}
  zero_mem' := by simp
  add_mem' {f f'} hf hf' := by
    have h : HasCentralCharacter Z χ (f + f') := hf.1.add hf'.1
    refine ⟨h, (hf.2.union hf'.2).of_isClosed_subset h.isClopen_image_support.isClosed ?_⟩
    rw [← image_union]
    exact image_mono (support_add f f')
  smul_mem' c f hf := by
    have h : HasCentralCharacter Z χ (c • f) := hf.1.smul c
    exact ⟨h, hf.2.of_isClosed_subset h.isClopen_image_support.isClosed
      (image_mono (support_const_smul_subset c f))⟩

@[simp]
theorem mem_compactlySupportedMod {f : LocallyConstant G A} :
    f ∈ compactlySupportedMod χ ↔
      HasCentralCharacter Z χ f ∧ IsCompact (((↑) : G → G ⧸ Z) '' support f) :=
  Iff.rfl

/-- Two test functions with central character `χ` are equal if they have the same values. -/
@[ext]
theorem compactlySupportedMod.ext {f f' : compactlySupportedMod χ}
    (h : ∀ g, (f : LocallyConstant G A) g = (f' : LocallyConstant G A) g) : f = f' :=
  Subtype.ext (LocallyConstant.ext h)

theorem compactlySupportedMod.hasCentralCharacter (f : compactlySupportedMod χ) :
    HasCentralCharacter Z χ (f : LocallyConstant G A) :=
  f.property.1

theorem compactlySupportedMod.isCompact_image_support (f : compactlySupportedMod χ) :
    IsCompact (((↑) : G → G ⧸ Z) '' support (f : LocallyConstant G A)) :=
  f.property.2

theorem compactlySupportedMod.apply_mul (f : compactlySupportedMod χ) (z : Z) (g : G) :
    (f : LocallyConstant G A) (g * z) = χ z * (f : LocallyConstant G A) g :=
  (hasCentralCharacter f).apply_mul z g

/-- A locally constant function with central character `χ` whose support lies in `C Z`, for a
compact set `C`, is a test function with central character `χ`. -/
theorem mem_compactlySupportedMod_of_support_subset_mul {f : LocallyConstant G A}
    (hf : HasCentralCharacter Z χ f) {C : Set G} (hC : IsCompact C) (h : support f ⊆ C * Z) :
    f ∈ compactlySupportedMod χ := by
  refine ⟨hf, (hC.image QuotientGroup.continuous_mk).of_isClosed_subset
    hf.isClopen_image_support.isClosed ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨c, hc, z, hz, rfl⟩ := h hg
  exact ⟨c, hc, (QuotientGroup.mk_mul_of_mem c hz).symm⟩

/-- **Test functions with trivial central character are test functions on `G ⧸ Z`.** -/
def compactlySupportedMod.toQuotient :
    compactlySupportedMod (A := A) (1 : Z →* Aˣ) ≃ₗ[A] compactlySupported A (G ⧸ Z) A where
  toFun f := ⟨f.val.liftQuotient fun a v hv ↦
      hasCentralCharacter_one_iff.1 (hasCentralCharacter f) ⟨v, hv⟩ a,
    mem_compactlySupported.2 <|
      (hasCompactSupport_liftQuotient_iff _ _).2 (isCompact_image_support f)⟩
  map_add' _ _ := by ext q; induction q using QuotientGroup.induction_on; simp
  map_smul' _ _ := by ext q; induction q using QuotientGroup.induction_on; simp
  invFun F := ⟨F.val.comap ⟨(↑), QuotientGroup.continuous_mk⟩,
    hasCentralCharacter_one_iff.2 fun z g ↦ by simp, by
      have hF := hasCompactSupport_iff_isCompact_support.1 (mem_compactlySupported.1 F.property)
      rw [← image_preimage_eq (support F.val) QuotientGroup.mk_surjective,
        ← support_comp_eq_preimage] at hF
      rwa [coe_comap]⟩
  left_inv _ := by ext; simp
  right_inv _ := by ext q; induction q using QuotientGroup.induction_on; simp

@[simp]
theorem compactlySupportedMod.toQuotient_apply_mk
    (f : compactlySupportedMod (A := A) (1 : Z →* Aˣ)) (g : G) :
    (toQuotient f : LocallyConstant (G ⧸ Z) A) g = (f : LocallyConstant G A) g :=
  liftQuotient_mk ..

@[simp]
theorem compactlySupportedMod.toQuotient_symm_apply (F : compactlySupported A (G ⧸ Z) A) (g : G) :
    (toQuotient.symm F : LocallyConstant G A) g = (F : LocallyConstant (G ⧸ Z) A) g :=
  (rfl)

section Twist

variable [SeparatelyContinuousMul G]

/-- **Multiplication by a smooth character `ψ` of `G`** sends test functions with central character
`χ` to test functions with central character `χ ψ|_Z`. The latter character is a variable `χ'`, with
the equation `χ' = χ ψ|_Z` as a hypothesis. -/
def compactlySupportedMod.mulCharacter {ψ : G →* Aˣ} (hψ : IsSmoothCharacter ψ)
    (h : ∀ z : Z, χ' z = χ z * ψ z) : compactlySupportedMod χ →ₗ[A] compactlySupportedMod χ' where
  toFun f :=
    ⟨f.val * hψ.toLocallyConstant, by
      have hχ : χ' = χ * ψ.comp Z.subtype := MonoidHom.ext h
      rw [mem_compactlySupportedMod, FunLike.coe_mul, hψ.coe_toLocallyConstant]
      refine ⟨hχ ▸ (hasCentralCharacter f).mul (hasCentralCharacter_val Z ψ), ?_⟩
      convert isCompact_image_support f using 2
      ext g
      simp⟩
  map_add' f f' := by ext; simp [add_mul]
  map_smul' c f := by ext; simp

@[simp]
theorem compactlySupportedMod.mulCharacter_apply {ψ : G →* Aˣ} (hψ : IsSmoothCharacter ψ)
    (h : ∀ z : Z, χ' z = χ z * ψ z) (f : compactlySupportedMod χ) (g : G) :
    (mulCharacter hψ h f : LocallyConstant G A) g = (f : LocallyConstant G A) g * ψ g := by
  simp [mulCharacter]

end Twist

section OrbitalIntegral

open Filter

variable [IsTopologicalGroup G] {χ : Subgroup.center G →* Aˣ}

omit [CommSemiring A] in
/-- For central `z`, conjugation of `g` by `a` and by `a z` gives the same element. -/
private theorem comap_conj_mul_of_mem_center (f : LocallyConstant G A) (g a : G) :
    ∀ z ∈ Subgroup.center G, f.comap ⟨fun x ↦ x⁻¹ * g * x, by fun_prop⟩ (a * z) =
      f.comap ⟨fun x ↦ x⁻¹ * g * x, by fun_prop⟩ a := fun z hz ↦ by
  have h : (a * z)⁻¹ * g * (a * z) = a⁻¹ * g * a := by
    rw [show (a * z)⁻¹ * g * (a * z) = z⁻¹ * (a⁻¹ * g * a * z) by group,
      Subgroup.mem_center_iff.1 hz, inv_mul_cancel_left]
  simp only [coe_comap_apply, ContinuousMap.coe_mk, h]

/-- **The integrand of an orbital integral modulo the centre**: the test function
`x Z ↦ f(x⁻¹ g x)` on `G ⧸ Z`, for a test function `f` with a central character. The hypothesis is
that `x⁻¹ g x` leaves every compact set modulo the centre `Z` as `x` does, so that this function has
compact support. It always holds if `G ⧸ Z` is compact. -/
def compactlySupportedMod.orbitalIntegrand (g : G)
    (hg : Tendsto (fun x : G ↦ ((x⁻¹ * g * x : G) : G ⧸ Subgroup.center G))
      (Filter.comap ((↑) : G → G ⧸ Subgroup.center G) (cocompact (G ⧸ Subgroup.center G)))
      (cocompact (G ⧸ Subgroup.center G))) :
    compactlySupportedMod χ →ₗ[A] compactlySupported A (G ⧸ Subgroup.center G) A where
  toFun f :=
    ⟨(f.val.comap ⟨fun x ↦ x⁻¹ * g * x, by fun_prop⟩).liftQuotient
      (comap_conj_mul_of_mem_center f.val g),
      mem_compactlySupported.2 <| hasCompactSupport_iff_isCompact_support.2 <| by
      obtain ⟨S, hS, h'⟩ := mem_comap.1
        (hg (compactlySupportedMod.isCompact_image_support f).compl_mem_cocompact)
      obtain ⟨C, hC, h⟩ := mem_cocompact.1 hS
      refine hC.of_isClosed_subset (isClopen_support _).isClosed fun q hq ↦ ?_
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      by_contra hx
      exact h' (h hx) ⟨_, by simpa using hq, rfl⟩⟩
  map_add' _ _ := by ext q; induction q using QuotientGroup.induction_on; simp
  map_smul' _ _ := by ext q; induction q using QuotientGroup.induction_on; simp

/-- The value of the integrand at `x` is `f(x⁻¹ g x)`. -/
@[simp]
theorem compactlySupportedMod.orbitalIntegrand_apply_mk (g : G)
    (hg : Tendsto (fun x : G ↦ ((x⁻¹ * g * x : G) : G ⧸ Subgroup.center G))
      (Filter.comap ((↑) : G → G ⧸ Subgroup.center G) (cocompact (G ⧸ Subgroup.center G)))
      (cocompact (G ⧸ Subgroup.center G))) (f : compactlySupportedMod χ) (x : G) :
    (compactlySupportedMod.orbitalIntegrand g hg f : LocallyConstant (G ⧸ Subgroup.center G) A) x =
      (f : LocallyConstant G A) (x⁻¹ * g * x) :=
  liftQuotient_mk ..

end OrbitalIntegral

end LocallyConstant

namespace TauCeti

open LocallyConstant (compactlySupportedMod)

variable (χ) in
/-- **Left translation** `(λ_g f)(x) = f(g⁻¹ x)` on the test functions with central character `χ`.
The subgroup `Z` acts on the right, so it need not be central. -/
def compactlySupportedModRep [SeparatelyContinuousMul G] :
    Representation A G (compactlySupportedMod χ) :=
  (locallyConstantRep A G G A).subrepresentation _ fun g f hf ↦ by
    have hs : support (locallyConstantRep A G G A g f) = g • support f := by
      rw [← support_comp_inv_smul]
      congr 1
      ext
      simp
    refine ⟨by simpa [hasCentralCharacter_iff] using hf.1.leftTranslate g⁻¹, ?_⟩
    rw [hs, image_smul_comm _ _ _ fun x ↦ (MulAction.Quotient.smul_coe Z g x).symm]
    exact hf.2.smul g

@[simp]
theorem compactlySupportedModRep_apply_coe [SeparatelyContinuousMul G] (g : G)
    (f : compactlySupportedMod χ) (x : G) :
    (compactlySupportedModRep χ g f : LocallyConstant G A) x =
      (f : LocallyConstant G A) (g⁻¹ * x) :=
  locallyConstantRep_apply g f.val x

/-- For the trivial character, the identification with test functions on `G ⧸ Z` commutes with left
translation. -/
@[simp]
theorem toQuotient_compactlySupportedModRep [SeparatelyContinuousMul G] (g : G)
    (f : compactlySupportedMod (A := A) (1 : Z →* Aˣ)) :
    compactlySupportedMod.toQuotient (compactlySupportedModRep 1 g f) =
      compactlySupportedRep A G (G ⧸ Z) A g (compactlySupportedMod.toQuotient f) := by
  ext q
  induction q using QuotientGroup.induction_on
  simp

/-- Multiplication by a smooth character `ψ` commutes with left translation by `g` up to the factor
`ψ(g)⁻¹`. -/
theorem compactlySupportedModRep_mulCharacter [SeparatelyContinuousMul G] {ψ : G →* Aˣ}
    (hψ : IsSmoothCharacter ψ) (h : ∀ z : Z, χ' z = χ z * ψ z) (g : G)
    (f : compactlySupportedMod χ) :
    compactlySupportedModRep χ' g (compactlySupportedMod.mulCharacter hψ h f) =
      (ψ g)⁻¹ • compactlySupportedMod.mulCharacter hψ h (compactlySupportedModRep χ g f) := by
  ext x
  simp [Units.smul_def, mul_left_comm]

/-- **A test function with a central character is uniformly locally constant**: it is invariant
under left translation by an open subgroup. So left translation is a smooth representation. -/
instance isSmooth_compactlySupportedModRep [IsTopologicalGroup G] :
    (compactlySupportedModRep χ).IsSmooth where
  isOpen_stabilizer f := by
    -- The function `x ↦ f(x⁻¹)` is a compactly supported section for the character `χ⁻¹` of `Z`.
    obtain ⟨K, hK1, hK⟩ := Representation.exists_mem_nhds_one_forall_eq_of_isCompact (Z := univ)
      (σ := Representation.ofLinearCharacter χ⁻¹)
      (s := fun x ↦ (f : LocallyConstant G A) (x : G)⁻¹)
      (f.val.isLocallyConstant.comp_continuous (continuous_subtypeVal.inv))
      (fun h x y hxy ↦ by
        rw [hxy, mul_inv_rev, ← Subgroup.coe_inv, compactlySupportedMod.apply_mul]
        simp)
      (by
        convert LocallyConstant.compactlySupportedMod.isCompact_image_support f using 1
        ext q
        exact ⟨fun ⟨x, hx, hq⟩ ↦ ⟨_, hx, hq⟩, fun ⟨x, hx, hq⟩ ↦
          ⟨⟨x⁻¹, by simp⟩, by simpa using hx, by simpa using hq⟩⟩)
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset hK1 fun k hk ↦
      Representation.mem_stabilizer.2 (LocallyConstant.compactlySupportedMod.ext fun x ↦ ?_))
    simpa using hK ⟨x⁻¹, by simp⟩ ⟨x⁻¹ * k, by simp⟩ (by simpa using hk)

end TauCeti
