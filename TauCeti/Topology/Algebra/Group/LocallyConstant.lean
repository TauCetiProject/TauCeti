/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import Mathlib.Topology.CompactOpen
public import TauCeti.Topology.LocallyConstant.Basic
public import TauCeti.Topology.LocallyConstant.Compact
import Mathlib.Topology.Separation.Connected
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
import TauCeti.Topology.ContinuousMap.LocallyConstant

/-!
# Locally constant functions on topological groups

The kernel of a homomorphism from a group with separately continuous multiplication is open exactly
when the homomorphism is `1` near `1` (`MonoidHom.isOpen_ker_iff_eventually_eq_one`, with its
additive form). Such a homomorphism whose kernel is open is locally constant, even when its codomain
is only a `MulOneClass` (`MonoidHom.isLocallyConstant_of_isOpen_ker`, with its additive form). Open
kernels are preserved by composition with a homomorphism out of the codomain
(`MonoidHom.isOpen_ker_comp_left`, with its additive form) and by taking integer multiples of
additive homomorphisms into an additive commutative group. Composition with a continuous open
homomorphism into the domain preserves and reflects open kernels (`MonoidHom.isOpen_ker_comp_iff`,
with its additive form). On a compact group a homomorphism with
open kernel has finite range (`MonoidHom.finite_range_of_isOpen_ker`), and when its codomain is a
commutative monoid it has finite order (`MonoidHom.isOfFinOrder_of_isOpen_ker`). The image of a
compact subgroup is finite when the kernel is open relative to it
(`MonoidHom.finite_image_of_isOpen_preimage_ker`). Conversely, a continuous homomorphism to a
`T₁` space with finite range has open kernel (`MonoidHom.isOpen_ker_of_finite_range`), so on a
compact group the kernel is open exactly when the range is finite
(`MonoidHom.isOpen_ker_iff_finite_range`). These criteria also have additive forms.
The pointwise inverse of a locally constant homomorphism to a commutative group is locally constant
(`IsLocallyConstant.monoidHom_inv`). If a character becomes locally constant after extending
scalars, it stays locally constant under further algebra maps (`IsLocallyConstant.map_algebraMap`).

A locally constant function `f : G → A` on a topological group is constant near each point, but
the neighbourhood on which it is constant depends on the point. On a *compact* group the
dependence disappears: there is a single open subgroup `V` with `f (x * v) = f x` for **every**
`x : G` and every `v : V`. This file records that subgroup,
`TauCeti.rightTranslationStabilizer f`, and its openness,
`TauCeti.isOpen_rightTranslationStabilizer`. The same holds on any topological group for a
locally constant function with compact support, which vanishes off a compact set
(`TauCeti.isOpen_rightTranslationStabilizer_of_hasCompactSupport`). On an additive group the
stabilizer is the subgroup of periods of `f`, `TauCeti.addRightTranslationStabilizer f`, so a
locally constant compactly supported function is periodic under an open subgroup
(`TauCeti.isOpen_addRightTranslationStabilizer_of_hasCompactSupport`). Both statements, and
invariance under small left translations
(`TauCeti.eventually_forall_mul_left_eq_of_hasCompactSupport`), are cases of the invariance of a
compactly supported locally constant function under any jointly continuous family of maps
`act · g` with `act z 1 = z` and `act (act z g) g⁻¹ = z`, for `g` near `1`
(`TauCeti.eventually_forall_apply_act_eq_of_hasCompactSupport`). Conversely, on any group with
continuous left translations, a function fixed by right translation by an open subgroup is
locally constant (`TauCeti.isLocallyConstant_of_le_rightTranslationStabilizer`). In particular,
it suffices that the right-translation stabilizer itself be open
(`TauCeti.isLocallyConstant_of_isOpen_rightTranslationStabilizer`).

Uniform local constancy is what makes the coinduced module of locally constant equivariant maps a
*discrete* `G`-module, its right-translation stabilizers being open. Since an open subgroup of a
compact group contains an open normal subgroup, the locally constant functions on a compact group
are exactly those factoring through a finite quotient `G ⧸ U`
(`TauCeti.isLocallyConstant_iff_exists_comp_quotientMk_eq`), and on a profinite group such
cylinder functions are dense among all continuous functions
(`TauCeti.dense_setOf_comp_quotientMk`).

The uniformity statement itself needs only a compact *set* `K ⊆ G` and continuous multiplication:
`IsLocallyConstant.exists_isOpen_forall_mem_mul_right_eq` is that statement, uniform in the point
`x ∈ K`, for the family `x ↦ f (x * σ p)`. The parameter map `σ` needs continuity only at the
chosen point; no associativity, identity or inverse is needed.

`IsLocallyConstant.exists_isOpen_forall_mul_right_eq` specializes to a compact space.

## Provenance

`MonoidHom.isOfFinOrder_of_isOpen_ker` (and its additive form
`AddMonoidHom.isOfFinAddOrder_of_isOpen_ker`) is adapted from
`New.QZChar.isOfFinAddOrder_of_compactSpace` in `src/Lib/General/Groups/ProfiniteCharacters.lean`
of grh-lean (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026
Anthropic, PBC).
-/

public section

namespace MonoidHom

variable {G A : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]

/-- The kernel of a homomorphism is open exactly when the homomorphism is `1` near `1`. -/
@[to_additive /-- The kernel of an additive homomorphism is open exactly when the homomorphism is
`0` near `0`. -/]
theorem isOpen_ker_iff_eventually_eq_one [MulOneClass A] (χ : G →* A) :
    IsOpen (χ.ker : Set G) ↔ ∀ᶠ g in nhds (1 : G), χ g = 1 :=
  ⟨fun h ↦ h.mem_nhds χ.ker.one_mem, χ.ker.isOpen_of_mem_nhds⟩

/-- Composing a homomorphism `f` with open kernel with any homomorphism `g` gives a homomorphism
`g ∘ f` with open kernel, since its kernel contains that of `f`. -/
@[to_additive /-- Composing an additive homomorphism `f` with open kernel with any additive
homomorphism `g` gives an additive homomorphism `g ∘ f` with open kernel, since its kernel contains
that of `f`. -/]
theorem isOpen_ker_comp_left {B : Type*} [MulOneClass A] [MulOneClass B] {f : G →* A}
    (hf : IsOpen (f.ker : Set G)) (g : A →* B) : IsOpen ((g.comp f).ker : Set G) :=
  Subgroup.isOpen_mono (fun x hx ↦ by simp [mem_ker.mp hx]) hf

/-- The composite of a homomorphism `χ` with a continuous open homomorphism `f` into its domain has
open kernel exactly when `χ` does. -/
@[to_additive /-- The composite of an additive homomorphism `χ` with a continuous open additive
homomorphism `f` into its domain has open kernel exactly when `χ` does. -/]
theorem isOpen_ker_comp_iff {G' : Type*} [Group G'] [TopologicalSpace G'] [MulOneClass A]
    (χ : G →* A) {f : G' →* G} (hf : Continuous f) (hf' : IsOpenMap f) :
    IsOpen ((χ.comp f).ker : Set G') ↔ IsOpen (χ.ker : Set G) := by
  rw [← comap_ker]
  exact ⟨fun h ↦ Subgroup.isOpen_mono (Subgroup.map_comap_le _ _) (hf' _ h), fun h ↦ h.preimage hf⟩

/-- A homomorphism with open kernel is locally constant. -/
@[to_additive /-- An additive homomorphism with open kernel is locally constant. -/]
theorem isLocallyConstant_of_isOpen_ker [MulOneClass A] (χ : G →* A)
    (hχ : IsOpen (χ.ker : Set G)) : IsLocallyConstant (χ : G → A) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x ↦ ?_
  -- Near `x`, the quotient `x⁻¹ * y` lies in the open kernel.
  have hopen : IsOpen ((fun y : G ↦ x⁻¹ * y) ⁻¹' (χ.ker : Set G)) :=
    hχ.preimage (continuous_id.const_mul x⁻¹)
  filter_upwards [hopen.mem_nhds (by simp)] with y hy
  exact χ.eq_iff.mpr hy

/-- A homomorphism with open kernel on a compact group has finite range. -/
@[to_additive /-- An additive homomorphism with open kernel on a compact additive group has finite
range. -/]
theorem finite_range_of_isOpen_ker [CompactSpace G] [MulOneClass A] (χ : G →* A)
    (hχ : IsOpen (χ.ker : Set G)) : (Set.range χ).Finite :=
  (χ.isLocallyConstant_of_isOpen_ker hχ).range_finite

/-- Let `I` be a compact subgroup of a group with separately continuous multiplication. If the
kernel of a homomorphism is open relative to `I`, then the image of `I` is finite. -/
@[to_additive /-- Let `I` be a compact additive subgroup of an additive group with separately
continuous addition. If the kernel of an additive homomorphism is open relative to `I`, then the
image of `I` is finite. -/]
theorem finite_image_of_isOpen_preimage_ker [MulOneClass A] (χ : G →* A)
    {I : Subgroup G} (hI : IsCompact (I : Set G))
    (hχ : IsOpen (((↑) : I → G) ⁻¹' (χ.ker : Set G))) : (χ '' (I : Set G)).Finite := by
  have : CompactSpace I := isCompact_iff_compactSpace.1 hI
  have : SeparatelyContinuousMul I := I.toSubmonoid.separatelyContinuousMul
  have hker : IsOpen ((χ.domRestrict I).ker : Set I) := by
    rwa [ker_domRestrict, Subgroup.coe_subgroupOf, Subgroup.coe_subtype]
  refine ((χ.domRestrict I).finite_range_of_isOpen_ker hker).subset ?_
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨⟨g, hg⟩, by simp⟩

/-- A homomorphism with open kernel from a compact group into a commutative monoid has finite
order. -/
@[to_additive /-- An additive homomorphism with open kernel from a compact additive group into an
additive commutative monoid has finite additive order. -/]
theorem isOfFinOrder_of_isOpen_ker [CompactSpace G] [CommMonoid A] (χ : G →* A)
    (hχ : IsOpen (χ.ker : Set G)) : IsOfFinOrder χ := by
  have : Finite (G ⧸ χ.ker) := Subgroup.quotient_finite_of_isOpen χ.ker hχ
  refine isOfFinOrder_iff_pow_eq_one.2
    ⟨χ.ker.index, Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite, ?_⟩
  ext g
  simpa [MonoidHom.mem_ker] using χ.ker.pow_index_mem g

omit [SeparatelyContinuousMul G] in
/-- A continuous homomorphism to a `T₁` space with finite range has open kernel. -/
@[to_additive /-- A continuous additive homomorphism to a `T₁` space with finite range has open
kernel. -/]
theorem isOpen_ker_of_finite_range [MulOneClass A] [TopologicalSpace A] [T1Space A]
    (χ : G →* A) (hχ : Continuous χ) (hfin : (Set.range χ).Finite) :
    IsOpen (χ.ker : Set G) :=
  (IsLocallyConstant.of_continuous_of_finite_range hχ hfin).isOpen_fiber 1

/-- A continuous homomorphism from a compact group to a `T₁` space has open kernel exactly when
its range is finite. Compactness is needed for the forward direction: the identity of `ℤ` with
the discrete topology has open kernel and infinite range. The `T₁` condition is needed for the
converse: the identity of a two-element group with the indiscrete topology has finite range and a
kernel that is not open. -/
@[to_additive /-- A continuous additive homomorphism from a compact additive group to a `T₁` space
has open kernel exactly when its range is finite. -/]
theorem isOpen_ker_iff_finite_range [CompactSpace G] [MulOneClass A] [TopologicalSpace A]
    [T1Space A] (χ : G →* A) (hχ : Continuous χ) :
    IsOpen (χ.ker : Set G) ↔ (Set.range χ).Finite :=
  ⟨χ.finite_range_of_isOpen_ker, χ.isOpen_ker_of_finite_range hχ⟩

end MonoidHom

namespace AddMonoidHom

variable {G A : Type*} [AddGroup G] [TopologicalSpace G] [SeparatelyContinuousAdd G]

/-- The kernel of an integer multiple of an additive homomorphism with open kernel is open. -/
theorem isOpen_ker_zsmul [AddCommGroup A] (χ : G →+ A)
    (hχ : IsOpen (χ.ker : Set G)) (k : ℤ) :
    IsOpen ((k • χ).ker : Set G) :=
  AddSubgroup.isOpen_mono (fun x hx ↦ by simp_all) hχ

end AddMonoidHom

/-- The inverse of a locally constant homomorphism to a commutative group is locally constant. -/
theorem IsLocallyConstant.monoidHom_inv {G M : Type*} [Monoid G] [TopologicalSpace G]
    [CommGroup M] {μ : G →* M} (hμ : IsLocallyConstant μ) : IsLocallyConstant ⇑(μ⁻¹) := by
  rw [show ⇑μ⁻¹ = (⇑μ)⁻¹ from funext (inv_apply μ)]
  exact hμ.inv

/-- Local constancy of a base character after scalar extension persists along algebra maps. -/
theorem IsLocallyConstant.map_algebraMap {Λ A B G : Type*} [CommSemiring Λ]
    [Semiring A] [Semiring B] [Algebra Λ A] [Algebra Λ B] [Monoid G] [TopologicalSpace G]
    {χ : G →* Λˣ} (hχ : IsLocallyConstant ((Units.map (algebraMap Λ A : Λ →* A)).comp χ))
    (f : A →ₐ[Λ] B) :
    IsLocallyConstant ((Units.map (algebraMap Λ B : Λ →* B)).comp χ) := by
  let φ := Units.map (f : A →* B)
  have he : (Units.map (algebraMap Λ B : Λ →* B)).comp χ =
      φ.comp ((Units.map (algebraMap Λ A : Λ →* A)).comp χ) := by
    ext g
    simp [φ]
  rw [he]
  exact hχ.comp φ

namespace IsLocallyConstant

variable {G : Type*} [Mul G] [TopologicalSpace G] [ContinuousMul G] {A : Type*}

/-- For a locally constant `f` on a space with continuous multiplication and a compact set `K`,
a family of right translations `σ : P → G` continuous at `p₀` leaves `x ↦ f (x * σ p)` unchanged
on a neighbourhood of `p₀`, uniformly in `x ∈ K`. Only `K` must be compact; no group structure
or continuity of `σ` away from `p₀` is needed. -/
@[to_additive /-- For a locally constant `f` on a space with continuous addition and a compact set
`K`, a family of right translations `σ : P → G` continuous at `p₀` leaves `x ↦ f (x + σ p)`
unchanged on a neighbourhood of `p₀`, uniformly in `x ∈ K`. -/]
theorem exists_isOpen_forall_mem_mul_right_eq
    {f : G → A} (hf : IsLocallyConstant f) {K : Set G} (hK : IsCompact K) {P : Type*}
    [TopologicalSpace P] {σ : P → G} (p₀ : P) (hσ : ContinuousAt σ p₀) :
    ∃ V : Set P, IsOpen V ∧ p₀ ∈ V ∧ ∀ p ∈ V, ∀ x ∈ K, f (x * σ p) = f (x * σ p₀) := by
  -- The compact-family lemma applied to `(x, g) ↦ f (x * g)` gives a uniform neighbourhood.
  obtain ⟨V, hVopen, hVσ, hV⟩ :=
    (hf.comp_continuous continuous_mul).exists_isOpen_forall_mem_eq hK (σ p₀)
  -- Continuity at `p₀` pulls this neighbourhood back to the parameter space.
  obtain ⟨W, hWV, hWopen, hWp₀⟩ :=
    mem_nhds_iff.mp (hσ.preimage_mem_nhds (hVopen.mem_nhds hVσ))
  exact ⟨W, hWopen, hWp₀, fun p hp x hx ↦ hV (σ p) (hWV hp) x hx⟩

/-- On a compact space with continuous multiplication, a family of right translations continuous
at `p₀` leaves a locally constant `f` unchanged near `p₀`, uniformly in the translated point. -/
theorem exists_isOpen_forall_mul_right_eq [CompactSpace G]
    {f : G → A} (hf : IsLocallyConstant f) {P : Type*} [TopologicalSpace P] {σ : P → G}
    (p₀ : P) (hσ : ContinuousAt σ p₀) :
    ∃ V : Set P, IsOpen V ∧ p₀ ∈ V ∧ ∀ p ∈ V, ∀ x : G, f (x * σ p) = f (x * σ p₀) := by
  simpa using exists_isOpen_forall_mem_mul_right_eq hf isCompact_univ p₀ hσ

end IsLocallyConstant

namespace TauCeti

variable {G : Type*} [Group G] {A : Type*}

/-- The **right-translation stabilizer** of `f : G → A`: the subgroup of those `g` with
`f (x * g) = f x` for every `x : G`. For a locally constant `f` on a compact group it is open
(`TauCeti.isOpen_rightTranslationStabilizer`), which is the sense in which `f` is *uniformly*
locally constant. -/
@[to_additive addRightTranslationStabilizer /-- The **additive right-translation stabilizer** of
`f : G → A`: the additive subgroup of the periods `g` of `f`, those with `f (x + g) = f x` for every
`x : G`. -/]
def rightTranslationStabilizer (f : G → A) : Subgroup G where
  carrier := {g | ∀ x : G, f (x * g) = f x}
  one_mem' x := by rw [mul_one]
  mul_mem' {g g'} hg hg' x := by rw [← mul_assoc, hg' (x * g), hg x]
  inv_mem' {g} hg x := by rw [← hg (x * g⁻¹), inv_mul_cancel_right]

@[to_additive (attr := simp) mem_addRightTranslationStabilizer]
theorem mem_rightTranslationStabilizer {f : G → A} {g : G} :
    g ∈ rightTranslationStabilizer f ↔ ∀ x : G, f (x * g) = f x := Iff.rfl

/-- Postcomposition can only enlarge the right-translation stabilizer. -/
@[to_additive addRightTranslationStabilizer_le_comp
/-- Postcomposition can only enlarge the right-translation stabilizer. -/]
theorem rightTranslationStabilizer_le_comp {B : Type*} (f : G → A) (a : A → B) :
    rightTranslationStabilizer f ≤ rightTranslationStabilizer (a ∘ f) :=
  fun _ hu ↦ mem_rightTranslationStabilizer.2 fun g ↦ by
    simp only [Function.comp_apply, mem_rightTranslationStabilizer.1 hu g]

section

open scoped Pointwise

variable {J : Subgroup G} {f g : G → A}

@[to_additive (dont_translate := G)]
theorem le_rightTranslationStabilizer_mul [Mul A]
    (hf : J ≤ rightTranslationStabilizer f) (hg : J ≤ rightTranslationStabilizer g) :
    J ≤ rightTranslationStabilizer (f * g) :=
  fun _ hu ↦ mem_rightTranslationStabilizer.mpr fun x ↦
    congrArg₂ (· * ·) (mem_rightTranslationStabilizer.mp (hf hu) x)
      (mem_rightTranslationStabilizer.mp (hg hu) x)

/-- Right translation by `y` carries right level `J` to `y J y⁻¹`. -/
theorem smul_le_rightTranslationStabilizer_comp_mul_right
    (hf : J ≤ rightTranslationStabilizer f) (y : G) :
    MulAut.conj y • J ≤ rightTranslationStabilizer (fun x ↦ f (x * y)) := by
  intro u hu
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
    MulAut.conj_apply, inv_inv] at hu
  refine mem_rightTranslationStabilizer.mpr fun x ↦ ?_
  simpa only [mul_assoc, mul_inv_cancel_left] using
    mem_rightTranslationStabilizer.mp (hf hu) (x * y)

end

/-- If right translation by an open subgroup `J` fixes `f`, then `f` is locally constant.
Indeed, the coset `x J` is an open neighbourhood of `x` on which `f` takes the value `f x`. -/
theorem isLocallyConstant_of_le_rightTranslationStabilizer [TopologicalSpace G]
    [ContinuousConstSMul G G] {J : Subgroup G} {f : G → A}
    (hJ : IsOpen (J : Set G)) (h : J ≤ rightTranslationStabilizer f) : IsLocallyConstant f := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x ↦ ?_
  have hU : IsOpen ((x⁻¹ * ·) ⁻¹' (J : Set G)) := hJ.preimage (continuous_const_smul x⁻¹)
  filter_upwards [hU.mem_nhds (by simp [one_mem])] with y hy
  simpa using mem_rightTranslationStabilizer.mp (h hy) x

/-- A function whose right-translation stabilizer is open is locally constant. -/
theorem isLocallyConstant_of_isOpen_rightTranslationStabilizer [TopologicalSpace G]
    [ContinuousConstSMul G G] {f : G → A} (hf : IsOpen (rightTranslationStabilizer f : Set G)) :
    IsLocallyConstant f :=
  isLocallyConstant_of_le_rightTranslationStabilizer hf le_rfl

/-- A locally constant function on a compact topological group is *uniformly* locally constant:
its right-translation stabilizer is an open subgroup, so a single open neighbourhood of `1` makes
`f (x * g) = f x` hold for every `x` simultaneously. -/
theorem isOpen_rightTranslationStabilizer [TopologicalSpace G] [ContinuousMul G]
    [CompactSpace G] {f : G → A} (hf : IsLocallyConstant f) :
    IsOpen (rightTranslationStabilizer f : Set G) := by
  -- Uniform local constancy near `1` gives a neighbourhood inside the stabilizer subgroup.
  obtain ⟨V, hVopen, hV1, hV⟩ :=
    hf.exists_isOpen_forall_mul_right_eq (1 : G) continuous_id.continuousAt
  refine Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset (hVopen.mem_nhds hV1)
    fun g hg x => ?_)
  simpa using hV g hg x

/-- **Uniform invariance of a test function under small translations.** Let `act : Z → G → Z` be
jointly continuous with `act z 1 = z` and `act (act z g) g⁻¹ = z`, for instance a continuous right
action. A locally constant function with compact support on `Z` is invariant under `act · g`,
uniformly in the point, for all `g` near `1`. -/
@[to_additive eventually_forall_apply_addAct_eq_of_hasCompactSupport /-- **Uniform invariance of a
test function under small translations.** Let `act : Z → G → Z` be jointly continuous with
`act z 0 = z` and `act (act z g) (-g) = z`, for instance a continuous additive right action. A
locally constant function with compact support on `Z` is invariant under `act · g`, uniformly in the
point, for all `g` near `0`. -/]
theorem eventually_forall_apply_act_eq_of_hasCompactSupport [TopologicalSpace G] [ContinuousInv G]
    {Z : Type*} [TopologicalSpace Z] [Zero A] {f : Z → A} (hf : IsLocallyConstant f)
    (hfc : HasCompactSupport f) {act : Z → G → Z} (hact : Continuous (Function.uncurry act))
    (hone : ∀ z, act z 1 = z) (hinv : ∀ z g, act (act z g) g⁻¹ = z) :
    ∀ᶠ g in nhds (1 : G), ∀ z, f (act z g) = f z := by
  -- Uniform local constancy on the compact support, near `1`.
  obtain ⟨V, hVopen, hV1, hV⟩ :=
    (hf.comp_continuous hact).exists_isOpen_forall_mem_eq hfc.isCompact (1 : G)
  have hVn : V ∈ nhds (1 : G) := hVopen.mem_nhds hV1
  have hVinv : Inv.inv ⁻¹' V ∈ nhds (1 : G) :=
    continuous_inv.continuousAt.preimage_mem_nhds (by rwa [inv_one])
  filter_upwards [hVn, hVinv] with g hg hg' z
  -- If `z` or `act z g` lies in the support, translate from that point; otherwise both values
  -- vanish.
  by_cases hz : z ∈ tsupport f
  · simpa [hone] using hV g hg z hz
  by_cases hzg : act z g ∈ tsupport f
  · simpa [hone, hinv] using (hV g⁻¹ hg' _ hzg).symm
  rw [image_eq_zero_of_notMem_tsupport hz, image_eq_zero_of_notMem_tsupport hzg]

/-- A locally constant function with compact support on a topological group is *uniformly*
locally constant: its right-translation stabilizer is an open subgroup. The group need not be
compact, since the function vanishes off its compact support. -/
@[to_additive isOpen_addRightTranslationStabilizer_of_hasCompactSupport /-- A locally constant
function with compact support on a topological additive group is *uniformly* locally constant: its
additive subgroup of periods is open. -/]
theorem isOpen_rightTranslationStabilizer_of_hasCompactSupport [TopologicalSpace G]
    [IsTopologicalGroup G] [Zero A] {f : G → A} (hf : IsLocallyConstant f)
    (hfc : HasCompactSupport f) : IsOpen (rightTranslationStabilizer f : Set G) :=
  Subgroup.isOpen_of_mem_nhds _ <| (eventually_forall_apply_act_eq_of_hasCompactSupport hf hfc
    continuous_mul mul_one mul_inv_cancel_right).mono fun _ hg =>
      mem_rightTranslationStabilizer.2 hg

/-- A locally constant function with compact support on a topological group is invariant under left
translation by every `g` near `1`, uniformly in the point. -/
@[to_additive /-- A locally constant function with compact support on a topological additive group
is invariant under left translation by every `g` near `0`, uniformly in the point. -/]
theorem eventually_forall_mul_left_eq_of_hasCompactSupport [TopologicalSpace G]
    [IsTopologicalGroup G] [Zero A] {f : G → A} (hf : IsLocallyConstant f)
    (hfc : HasCompactSupport f) : ∀ᶠ g in nhds (1 : G), ∀ x, f (g * x) = f x :=
  eventually_forall_apply_act_eq_of_hasCompactSupport (act := fun x g => g * x) hf hfc
    (by fun_prop) one_mul fun _ _ => inv_mul_cancel_left _ _

end TauCeti

namespace IsLocallyConstant

variable {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G] [CompactSpace G]
  {A : Type*}

/-- A locally constant function on a compact group with continuous multiplication factors through
the quotient by an open normal subgroup. -/
theorem exists_comp_quotientMk_eq {f : G → A} (hf : IsLocallyConstant f) :
    ∃ (U : OpenNormalSubgroup G) (g : G ⧸ U.toSubgroup → A), g ∘ (↑) = f := by
  -- The open stabilizer `S` of `f` under right translation contains an open normal subgroup.
  let S : OpenSubgroup G :=
    ⟨TauCeti.rightTranslationStabilizer f, TauCeti.isOpen_rightTranslationStabilizer hf⟩
  have := S.finiteIndex_toSubgroup
  obtain ⟨U, hU, -⟩ := S.exists_openNormalSubgroup_le
  have hrel : ∀ x y : G, QuotientGroup.leftRel U.toSubgroup x y → f x = f y := fun x y hxy ↦ by
    simpa using (TauCeti.mem_rightTranslationStabilizer.mp
      (hU (QuotientGroup.leftRel_apply.mp hxy)) x).symm
  exact ⟨U, fun q ↦ Quotient.liftOn' q f hrel, rfl⟩

end IsLocallyConstant

namespace TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]

/-- A function on a compact group with continuous multiplication is locally constant exactly when it
factors through the finite quotient by some open normal subgroup. -/
theorem isLocallyConstant_iff_exists_comp_quotientMk_eq [ContinuousMul G] {A : Type*} {f : G → A} :
    IsLocallyConstant f ↔ ∃ (U : OpenNormalSubgroup G) (g : G ⧸ U.toSubgroup → A), g ∘ (↑) = f := by
  refine ⟨IsLocallyConstant.exists_comp_quotientMk_eq, ?_⟩
  rintro ⟨U, g, rfl⟩
  exact (IsLocallyConstant.of_discrete g).comp_continuous QuotientGroup.continuous_mk

variable [IsTopologicalGroup G] [TotallyDisconnectedSpace G]

/-- **Density of cylinder functions.** On a profinite group, the continuous functions that factor
through the quotient by some open normal subgroup are dense in `C(G, R)` for every topological
space `R`, with the compact-open topology. When `R` is a uniform space, this is the topology of
uniform convergence. -/
theorem dense_setOf_comp_quotientMk (R : Type*) [TopologicalSpace R] :
    Dense {F : C(G, R) |
      ∃ (U : OpenNormalSubgroup G) (g : G ⧸ U.toSubgroup → R), g ∘ (↑) = F} := by
  -- Locally constant functions are dense, and each one factors through a finite quotient.
  refine LocallyConstant.denseRange_toContinuousMap.mono <| Set.range_subset_iff.mpr fun f ↦ ?_
  rw [Set.mem_ofPred_eq, LocallyConstant.coe_continuousMap]
  exact f.isLocallyConstant.exists_comp_quotientMk_eq

end TauCeti
