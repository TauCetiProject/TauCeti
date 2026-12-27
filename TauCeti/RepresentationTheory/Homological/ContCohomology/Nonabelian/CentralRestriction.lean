/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Inflation

/-!
# Classes with a central restriction to a normal subgroup

Let `N` be a normal subgroup of a topological group `W` that acts trivially on the `W`-group `A`,
and let `Z` be a central subgroup of `A`. This file defines the set `H¹(N → W, Z → A)` of the
classes of the continuous cocycles `f : W → A` with `f n ∈ Z` for all `n ∈ N`. The restriction of
such a cocycle to `N` is a continuous homomorphism `φ : N → Z` with `φ (w n w⁻¹) = w • φ n`. It
depends only on the class. A class has the trivial restriction exactly when it is inflated from
`W ⧸ N`, so

`1 → H¹(W ⧸ N, A) → H¹(N → W, Z → A) → Hom_W(N, Z)`

is exact.

The example is Kaletha's cohomology set for rigid inner twists. There `F` is a local field of
characteristic zero, `W` is an extension of the absolute Galois group of `F` by a profinite group
`u`, `N = u`, and `A` and `Z` are the points over the algebraic closure of an affine algebraic group
and of a finite central subgroup. Then `A` is discrete, and the algebraic homomorphisms from `u` to
the finite group `Z` are the continuous ones.

## Main definitions

* `TauCeti.NonabelianH1.centralRestriction N Z`: the set `H¹(N → W, Z → A)`, as a subset of
  `H¹(W, A)`.
* `TauCeti.NonabelianH1.restrictHom`: the restriction of a class to `N`, a continuous homomorphism
  `N → Z`.
* `TauCeti.NonabelianH1.centralRestrictionCongr`: the bijection for an isomorphism of
  topological groups identifying the subgroups and preserving the actions on `A`.

## Main results

* `TauCeti.NonabelianH1.restrictHom_conj`: the restriction is equivariant.
* `TauCeti.NonabelianH1.coe_restrictHom_map_apply`: the restriction is natural in `N → W` and
  `Z → A`.
* `TauCeti.NonabelianH1.restrictHom_eq_one_iff`: exactness of the sequence above.
* `TauCeti.NonabelianH1.map_mem_centralRestriction`: functoriality in `N → W` and `Z → A`.
* `TauCeti.NonabelianH1.centralRestriction_bot`: for `Z = 1` the set is `H¹(W ⧸ N, A)`.

## References

* T. Kaletha, *Rigid inner forms of real and p-adic groups*, §3.2.
-/

public section

namespace TauCeti.NonabelianH1

variable {W A : Type*} [Group W] [TopologicalSpace W] [Group A] [TopologicalSpace A]
  [MulDistribMulAction W A] {N : Subgroup W} {Z : Subgroup A}

namespace Cocycle

/-- The restriction to `N` of a cocycle with values in `Z` on `N`, if `N` acts trivially on `A`. -/
def restrictHom (f : Cocycle W A) (hN : ∀ n ∈ N, ∀ a : A, n • a = a) (hf : ∀ n ∈ N, f n ∈ Z) :
    N →ₜ* Z where
  toFun n := ⟨f n, hf n n.property⟩
  map_one' := Subtype.ext (by simp)
  map_mul' m n := Subtype.ext (by simp [f.apply_mul, hN m m.property])
  continuous_toFun := by fun_prop

@[simp]
theorem coe_restrictHom_apply (f : Cocycle W A) (hN : ∀ n ∈ N, ∀ a : A, n • a = a)
    (hf : ∀ n ∈ N, f n ∈ Z) (n : N) : (f.restrictHom hN hf n : A) = f n :=
  (rfl)

end Cocycle

variable (N Z) in
/-- The set `H¹(N → W, Z → A)` of the classes in `H¹(W, A)` of the cocycles with values in `Z` on
the subgroup `N`. -/
def centralRestriction : Set (NonabelianH1 W A) :=
  mk '' {f | ∀ n ∈ N, f n ∈ Z}

theorem mem_centralRestriction_iff {c : NonabelianH1 W A} :
    c ∈ centralRestriction N Z ↔ ∃ f : Cocycle W A, (∀ n ∈ N, f n ∈ Z) ∧ mk f = c :=
  Iff.rfl

/-- If `N` acts trivially and `Z` is central, each cocycle in a class of `H¹(N → W, Z → A)` has
values in `Z` on `N`. -/
theorem mk_mem_centralRestriction_iff (hN : ∀ n ∈ N, ∀ a : A, n • a = a)
    (hZ : Z ≤ Subgroup.center A) {f : Cocycle W A} :
    mk f ∈ centralRestriction N Z ↔ ∀ n ∈ N, f n ∈ Z := by
  refine ⟨fun ⟨f', hf', h⟩ n hn ↦ ?_, fun hf ↦ ⟨f, hf, rfl⟩⟩
  rw [Cocycle.apply_eq_of_equiv_of_mem_center (mk_eq_mk_iff.1 h) (hN n hn) (hZ (hf' n hn))]
  exact hf' n hn

/-- The base point lies in `H¹(N → W, Z → A)`. -/
@[simp]
theorem one_mem_centralRestriction : (1 : NonabelianH1 W A) ∈ centralRestriction N Z :=
  ⟨1, fun _ _ ↦ by simp [Z.one_mem], mk_one⟩

/-- For `Z ≤ Z'` the transition map is the inclusion of subsets of `H¹(W, A)`, so it is
injective. -/
theorem centralRestriction_mono {Z' : Subgroup A} (h : Z ≤ Z') :
    centralRestriction N Z ⊆ (centralRestriction N Z' : Set (NonabelianH1 W A)) :=
  Set.image_mono fun _ hf n hn ↦ h (hf n hn)

/-- **Functoriality.** A compatible pair `ψ : W' → W`, `φ : A → A'` with `ψ N' ⊆ N` and `φ Z ⊆ Z'`
sends `H¹(N → W, Z → A)` to `H¹(N' → W', Z' → A')`. -/
theorem map_mem_centralRestriction {W' A' : Type*} [Group W'] [TopologicalSpace W'] [Group A']
    [TopologicalSpace A'] [MulDistribMulAction W' A'] {N' : Subgroup W'} {Z' : Subgroup A'}
    (ψ : W' →ₜ* W) (φ : A →ₜ* A') (h : ∀ (g : W') (a : A), φ (ψ g • a) = g • φ a)
    (hψ : ∀ n ∈ N', ψ n ∈ N) (hφ : ∀ z ∈ Z, φ z ∈ Z') {c : NonabelianH1 W A}
    (hc : c ∈ centralRestriction N Z) : map ψ φ h c ∈ centralRestriction N' Z' := by
  obtain ⟨f, hf, rfl⟩ := hc
  exact ⟨f.map ψ φ h, fun n hn ↦ by
    rw [Cocycle.map_apply]
    exact hφ _ (hf _ (hψ n hn)), (map_mk ψ φ h f).symm⟩

/-- For `Z = 1` the set `H¹(N → W, Z → A)` is the image of the injective inflation map from
`H¹(W ⧸ N, Aᴺ)`. -/
theorem centralRestriction_bot [N.Normal] :
    centralRestriction N (⊥ : Subgroup A) = Set.range (infl (A := A) N) := by
  ext c
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨mk (f.descend N fun n hn ↦ Subgroup.mem_bot.1 (hf n hn)), infl_mk_descend N f _⟩
  · rintro ⟨d, rfl⟩
    induction d using induction_on with | mk d =>
    exact ⟨_, fun n hn ↦ Subgroup.mem_bot.2 (Cocycle.map_quotientMk_apply_of_mem d hn),
      (infl_mk N d).symm⟩

section RestrictHom

variable (hN : ∀ n ∈ N, ∀ a : A, n • a = a) (hZ : Z ≤ Subgroup.center A)

/-- The restriction to `N` of a class in `H¹(N → W, Z → A)`, defined with a chosen cocycle in the
class which has values in `Z` on `N`. If `Z` is central, it is the restriction of each cocycle in
the class, by `TauCeti.NonabelianH1.coe_restrictHom_mk_apply`. -/
noncomputable def restrictHom (c : (centralRestriction N Z : Set (NonabelianH1 W A))) : N →ₜ* Z :=
  (mem_centralRestriction_iff.1 c.property).choose.restrictHom hN
    (mem_centralRestriction_iff.1 c.property).choose_spec.1

include hZ in
/-- The restriction of the class of a cocycle is the restriction of the cocycle. -/
@[simp]
theorem coe_restrictHom_mk_apply (f : Cocycle W A) (hf : mk f ∈ centralRestriction N Z)
    (n : N) :
    (restrictHom hN ⟨mk f, hf⟩ n : A) = f n := by
  have h := (mem_centralRestriction_iff.1 hf).choose_spec
  rw [restrictHom, Cocycle.coe_restrictHom_apply]
  exact (Cocycle.apply_eq_of_equiv_of_mem_center (mk_eq_mk_iff.1 h.2) (hN n n.property)
    (hZ (h.1 n n.property))).symm

include hZ in
/-- The restriction to `N` of the base point is trivial. -/
@[simp]
theorem restrictHom_one :
    restrictHom hN ⟨(1 : NonabelianH1 W A), one_mem_centralRestriction⟩ = (1 : N →ₜ* Z) := by
  ext n
  have h := coe_restrictHom_mk_apply hN hZ (1 : Cocycle W A)
    (by rw [mk_one]; exact one_mem_centralRestriction) n
  simpa using h

include hZ in
/-- **Naturality.** The restriction to `N` commutes with the maps of
`TauCeti.NonabelianH1.map_mem_centralRestriction`. -/
theorem coe_restrictHom_map_apply {W' A' : Type*} [Group W'] [TopologicalSpace W'] [Group A']
    [TopologicalSpace A'] [MulDistribMulAction W' A'] {N' : Subgroup W'} {Z' : Subgroup A'}
    (hN' : ∀ n ∈ N', ∀ a : A', n • a = a) (hZ' : Z' ≤ Subgroup.center A')
    (ψ : W' →ₜ* W) (φ : A →ₜ* A') (h : ∀ (g : W') (a : A), φ (ψ g • a) = g • φ a)
    (hψ : ∀ n ∈ N', ψ n ∈ N) (hφ : ∀ z ∈ Z, φ z ∈ Z')
    (c : (centralRestriction N Z : Set (NonabelianH1 W A))) (n : N') :
    (restrictHom hN' ⟨map ψ φ h c, map_mem_centralRestriction ψ φ h hψ hφ c.property⟩ n : A') =
      φ (restrictHom hN c ⟨ψ n, hψ n n.property⟩) := by
  obtain ⟨c, hc⟩ := c
  induction c using induction_on with | mk f =>
  simp only [map_mk]
  rw [coe_restrictHom_mk_apply hN' hZ', coe_restrictHom_mk_apply hN hZ, Cocycle.map_apply]

/-- The restriction to `N` does not change if the central subgroup `Z` is enlarged. -/
theorem coe_restrictHom_mono_apply {Z' : Subgroup A} (hZ' : Z' ≤ Subgroup.center A) (h : Z ≤ Z')
    (c : (centralRestriction N Z : Set (NonabelianH1 W A))) (n : N) :
    (restrictHom hN ⟨c, centralRestriction_mono h c.property⟩ n : A) = restrictHom hN c n := by
  obtain ⟨c, hc⟩ := c
  induction c using induction_on with | mk f =>
  rw [coe_restrictHom_mk_apply hN hZ', coe_restrictHom_mk_apply hN (h.trans hZ')]

include hZ in
/-- The restriction to `N` is equivariant for the conjugation on `N` and the action of `W`. -/
theorem restrictHom_conj [N.Normal] (c : (centralRestriction N Z : Set (NonabelianH1 W A)))
    (w : W) (n : N) :
    (restrictHom hN c ⟨w * n * w⁻¹, ‹N.Normal›.conj_mem n n.property w⟩ : A) =
      w • (restrictHom hN c n : A) := by
  obtain ⟨c, hc⟩ := c
  induction c using induction_on with | mk f =>
  have hf := (mk_mem_centralRestriction_iff hN hZ).1 hc
  rw [coe_restrictHom_mk_apply hN hZ, coe_restrictHom_mk_apply hN hZ]
  exact f.apply_conj_of_mem_center w (hN _ (‹N.Normal›.conj_mem n n.property w))
    (hZ (hf n n.property))

include hZ in
/-- **Inflation–restriction.** A class in `H¹(N → W, Z → A)` has the trivial restriction to `N`
exactly when it is inflated from `W ⧸ N`. Inflation is injective by
`TauCeti.NonabelianH1.infl_injective`. -/
theorem restrictHom_eq_one_iff [N.Normal] (c : (centralRestriction N Z : Set (NonabelianH1 W A))) :
    restrictHom hN c = 1 ↔ (c : NonabelianH1 W A) ∈ Set.range (infl N) := by
  obtain ⟨c, hc⟩ := c
  induction c using induction_on with | mk f =>
  rw [← centralRestriction_bot, mk_mem_centralRestriction_iff hN bot_le]
  refine ⟨fun h n hn ↦ ?_, fun h ↦ ?_⟩
  · rw [← coe_restrictHom_mk_apply hN hZ f hc ⟨n, hn⟩, h]
    simp
  · ext n
    rw [coe_restrictHom_mk_apply hN hZ, Subgroup.mem_bot.1 (h n n.property)]
    simp

end RestrictHom

/-- For `Z = 1`, inflation is a bijection from `H¹(W ⧸ N, Aᴺ)` to `H¹(N → W, 1 → A)`. -/
noncomputable def centralRestrictionBotEquiv [N.Normal] :
    NonabelianH1 (W ⧸ N) (FixedPoints.subgroup N A) ≃
      centralRestriction N (⊥ : Subgroup A) :=
  (Equiv.ofInjective _ (infl_injective N)).trans (Set.equivOfEq centralRestriction_bot.symm)

@[simp]
theorem coe_centralRestrictionBotEquiv_apply [N.Normal]
    (c : NonabelianH1 (W ⧸ N) (FixedPoints.subgroup N A)) :
    (centralRestrictionBotEquiv c : NonabelianH1 W A) = infl N c :=
  (rfl)

@[simp]
theorem infl_centralRestrictionBotEquiv_symm_apply [N.Normal]
    (c : (centralRestriction N ⊥ : Set (NonabelianH1 W A))) :
    infl N (centralRestrictionBotEquiv.symm c) = c :=
  congrArg Subtype.val (centralRestrictionBotEquiv.apply_symm_apply c)

@[simp]
theorem centralRestrictionBotEquiv_symm_apply_infl [N.Normal]
    (c : NonabelianH1 (W ⧸ N) (FixedPoints.subgroup N A))
    (hc : infl N c ∈ centralRestriction N (⊥ : Subgroup A)) :
    centralRestrictionBotEquiv.symm ⟨infl N c, hc⟩ = c :=
  (Equiv.symm_apply_eq _).2 (Subtype.ext (coe_centralRestrictionBotEquiv_apply c).symm)

@[simp]
theorem centralRestrictionBotEquiv_one [N.Normal] :
    centralRestrictionBotEquiv (1 : NonabelianH1 (W ⧸ N) (FixedPoints.subgroup N A)) =
      ⟨1, one_mem_centralRestriction⟩ :=
  Subtype.ext ((coe_centralRestrictionBotEquiv_apply _).trans (infl_one N))

@[simp]
theorem centralRestrictionBotEquiv_symm_one [N.Normal] :
    (centralRestrictionBotEquiv (N := N)).symm
      ⟨(1 : NonabelianH1 W A), one_mem_centralRestriction⟩ = 1 :=
  (Equiv.symm_apply_eq _).2 centralRestrictionBotEquiv_one.symm

section Congr

variable {W' : Type*} [Group W'] [TopologicalSpace W'] [MulDistribMulAction W' A]
  {N' : Subgroup W'}

/-- Compatibility with the actions on `A` passes to the inverse isomorphism. -/
theorem centralRestrictionCongr_symm_compatible (e : W' ≃ₜ* W)
    (he : ∀ (w : W') (a : A), e w • a = w • a) :
    ∀ (w : W) (a : A), ContinuousMonoidHom.id A (e.symm.toContinuousMonoidHom w • a) =
      w • a := by
  intro w a
  simp only [ContinuousMulEquiv.coe_toContinuousMonoidHom, ContinuousMonoidHom.coe_id, id_eq]
  rw [← he, e.apply_symm_apply]

/-- The bijection `H¹(N → W, Z → A) ≃ H¹(N' → W', Z → A)` of an isomorphism `e : W' ≃ W` of
topological groups that is compatible with the actions on `A` and identifies `N'` with `N`. -/
def centralRestrictionCongr (e : W' ≃ₜ* W) (he : ∀ (w : W') (a : A), e w • a = w • a)
    (hN : ∀ w, e w ∈ N ↔ w ∈ N') (Z : Subgroup A) :
    (centralRestriction N Z : Set (NonabelianH1 W A)) ≃
      (centralRestriction N' Z : Set (NonabelianH1 W' A)) where
  toFun c := ⟨map e.toContinuousMonoidHom (.id A) he c,
    map_mem_centralRestriction _ _ _ (fun w hw ↦ (hN w).2 hw) (fun _ hz ↦ hz) c.property⟩
  invFun c := ⟨map e.symm.toContinuousMonoidHom (.id A)
    (centralRestrictionCongr_symm_compatible e he) c,
    map_mem_centralRestriction _ _ _ (fun w hw ↦ (hN _).1 (by simpa using hw)) (fun _ hz ↦ hz)
      c.property⟩
  left_inv c := Subtype.ext <|
    map_leftInverse _ _ (fun w ↦ by simp) (fun _ ↦ by simp) c.val
  right_inv c := Subtype.ext <|
    map_leftInverse _ _ (fun w ↦ by simp) (fun _ ↦ by simp) c.val

@[simp]
theorem coe_centralRestrictionCongr_apply (e : W' ≃ₜ* W)
    (he : ∀ (w : W') (a : A), e w • a = w • a) (hN : ∀ w, e w ∈ N ↔ w ∈ N') (Z : Subgroup A)
    (c : (centralRestriction N Z : Set (NonabelianH1 W A))) :
    (centralRestrictionCongr e he hN Z c : NonabelianH1 W' A) =
      map e.toContinuousMonoidHom (.id A) he c :=
  (rfl)

@[simp]
theorem coe_centralRestrictionCongr_symm_apply (e : W' ≃ₜ* W)
    (he : ∀ (w : W') (a : A), e w • a = w • a) (hN : ∀ w, e w ∈ N ↔ w ∈ N') (Z : Subgroup A)
    (c : (centralRestriction N' Z : Set (NonabelianH1 W' A))) :
    ((centralRestrictionCongr e he hN Z).symm c : NonabelianH1 W A) =
      map e.symm.toContinuousMonoidHom (.id A) (centralRestrictionCongr_symm_compatible e he) c :=
  (rfl)

variable (e : W' ≃ₜ* W) (he : ∀ (w : W') (a : A), e w • a = w • a)
  (hN : ∀ w, e w ∈ N ↔ w ∈ N')

@[simp]
theorem centralRestrictionCongr_one (Z : Subgroup A) :
    centralRestrictionCongr e he hN Z ⟨1, one_mem_centralRestriction⟩ =
      ⟨1, one_mem_centralRestriction⟩ := by
  apply Subtype.ext
  rw [coe_centralRestrictionCongr_apply]
  exact map_one e.toContinuousMonoidHom (.id A) he

@[simp]
theorem centralRestrictionCongr_symm_one (Z : Subgroup A) :
    (centralRestrictionCongr e he hN Z).symm ⟨1, one_mem_centralRestriction⟩ =
      ⟨1, one_mem_centralRestriction⟩ := by
  apply Subtype.ext
  rw [coe_centralRestrictionCongr_symm_apply]
  exact map_one e.symm.toContinuousMonoidHom (.id A) (centralRestrictionCongr_symm_compatible e he)

/-- If `N` acts trivially and `Z` is central, the bijection transports restriction along the
isomorphism of subgroups. Compatibility with `e` gives the trivial action of `N'`. -/
theorem coe_restrictHom_centralRestrictionCongr_apply
    (ht : ∀ n ∈ N, ∀ a : A, n • a = a) (hZ : Z ≤ Subgroup.center A)
    (c : (centralRestriction N Z : Set (NonabelianH1 W A))) (n : N') :
    let ht' : ∀ w ∈ N', ∀ a : A, w • a = a :=
      fun w hw a ↦ (he w a).symm.trans (ht (e w) ((hN w).2 hw) a)
    (restrictHom ht' (centralRestrictionCongr e he hN Z c) n : A) =
      restrictHom ht c ⟨e n, (hN n).2 n.property⟩ := by
  intro ht'
  have hψ : ∀ w ∈ N', e.toContinuousMonoidHom w ∈ N := fun w hw ↦ (hN w).2 hw
  have hφ : ∀ z ∈ Z, ContinuousMonoidHom.id A z ∈ Z := fun _ hz ↦ hz
  have hmap : centralRestrictionCongr e he hN Z c =
      ⟨map e.toContinuousMonoidHom (.id A) he c,
        map_mem_centralRestriction e.toContinuousMonoidHom (.id A) he hψ hφ c.property⟩ :=
    Subtype.ext (coe_centralRestrictionCongr_apply e he hN Z c)
  rw [hmap]
  simpa only [ContinuousMonoidHom.coe_id, id_eq, ContinuousMulEquiv.coe_toContinuousMonoidHom] using
    coe_restrictHom_map_apply ht hZ ht' hZ e.toContinuousMonoidHom (.id A) he hψ hφ c n

end Congr

end TauCeti.NonabelianH1
