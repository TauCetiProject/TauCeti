/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import TauCeti.Algebra.MonoidAlgebra.ComapDomain
public import TauCeti.GroupTheory.PGroup.FixedPointSum
public import TauCeti.GroupTheory.Subgroup.Centralizer
public import TauCeti.RepresentationTheory.GroupAlgebra.RelativeTrace
import TauCeti.Algebra.Group.Subgroup.Pointwise
import TauCeti.Algebra.MonoidAlgebra.MapDomain

/-!
# The Brauer homomorphism

For a subgroup `P` of `G`, the **Brauer projection** `Br_P : R[G] → R[C_G(P)]` keeps the
coefficients of an element of `R[G]` on the centralizer `C_G(P)` and discards the others
(`TauCeti.brauerProjection`). It is `R`-linear on all of `R[G]` and is not multiplicative there:
in `S₃` with `P = ⟨(12)⟩` and `r` a `3`-cycle, `Br_P(r · r²) = 1` while `Br_P(r) = Br_P(r²) = 0`.
It vanishes exactly on the elements with no coefficient on `C_G(P)`, and conjugation by `g`
carries its kernel at `P` to its kernel at `gPg⁻¹`. Since `x` has finite support, `Br_Q(x) ≠ 0`
for every `Q` in a nonempty directed family of subgroups implies the same at their supremum.

When `P` is a `p`-group and `R` has characteristic `p`, `Br_P` is multiplicative on the fixed
points `R[G]^P` of conjugation by `P` (`TauCeti.brauerProjection_mul`), and so restricts to an
algebra homomorphism `R[G]^P → R[C_G(P)]`, the **Brauer homomorphism** (`TauCeti.brauerHom`).
Both hypotheses are needed: over `ℚ`, `x = r + r²` gives
`Br_P(x²) = 2` but `Br_P(x)² = 0`; and over `𝔽₂` with `P = C₃` and `x` the sum of the
transpositions, `Br_P(x²) = 1 + r + r²` but `Br_P(x)² = 0`.

For a `p`-group `P` in characteristic `p`, every `x ∈ R[G]^P` acts as `Br_P(x)` on an
`R[G]`-module on which `P` acts trivially
(`TauCeti.smul_eq_mapDomainRingHom_brauerProjection_smul`): the other coefficients of `x` come in
orbits of conjugation by `P` of size divisible by `p`.

For `Q ≤ P`, `C_G(P) ≤ C_G(Q)` and `Br_P` factors through `Br_Q`
(`TauCeti.brauerProjection_eq_comapDomain`).

The Brauer projection of an element of `R[G]` invariant under conjugation by `N_G(P)` is again
invariant under `N_G(P)`, which acts on `C_G(P)`
(`TauCeti.coeff_brauerProjection_conj_of_mem_conjInvariants`). In particular the image of
`Z(R[G])` lies in `R[C_G(P)]^{N_G(P)}`.

For a `p`-group `P` in characteristic `p`, the kernel of `brauerHom` is the sum of the relative
trace ideals `R[G]^P_Q` (`TauCeti.relTraceIdeal`) over `Q < P`: see
`TauCeti.brauerProjection_relTrace_eq_zero` and `TauCeti.ker_brauerHom` in
`TauCeti.RepresentationTheory.GroupAlgebra.Brauer.Kernel`. The defect groups of the blocks of
`R[G]` are the maximal `p`-subgroups `P` on which the Brauer homomorphism of the block idempotent
is nonzero; this is not formalized here.

## Main definitions

* `TauCeti.brauerProjection P`: the coefficient projection `R[G] → R[C_G(P)]`.
* `TauCeti.brauerHom hP`: the Brauer homomorphism `R[G]^P →ₐ[R] R[C_G(P)]` for a `p`-group `P`
  in characteristic `p`.

## Main results

* `TauCeti.coeff_mapDomainRingHom_brauerProjection`: pushed forward to `R[G]`, `Br_P(x)` keeps
  the coefficients of `x` on `C_G(P)`.
* `TauCeti.brauerProjection_eq_zero_iff`: `Br_P(x) = 0` exactly when `x` vanishes on `C_G(P)`.
* `TauCeti.brauerProjection_ne_zero_of_le`: if `Br_P(x) ≠ 0`, then `Br_Q(x) ≠ 0` for `Q ≤ P`.
* `TauCeti.brauerProjection_mapRingHom`: `Br_P` commutes with a change of coefficients
  `f : R →+* S`, and `TauCeti.brauerProjection_mapRingHom_eq_zero_iff`: for injective `f`,
  `Br_P(f x) = 0 ↔ Br_P(x) = 0`.
* `TauCeti.brauerProjection_sSup_ne_zero_of_directedOn`: if `Br_Q(x) ≠ 0` for every `Q` in a
  nonempty directed family `c`, then `Br_{sSup c}(x) ≠ 0`.
* `TauCeti.brauerProjection_mapDomain_subtypeVal`: `Br_P` is a retraction of the inclusion
  `R[C_G(P)] → R[G]`.
* `TauCeti.brauerProjection_mapDomain_subtypeVal_brauerProjection`: `Br_P ∘ Br_Q = Br_P` for
  `Q ≤ P`.
* `TauCeti.brauerProjection_mem_center`: `Br_P` sends central elements to central elements.
* `TauCeti.mapDomainRingHom_brauerProjection_map`: `Br_{f(P)}(f x) = f(Br_P(x))` for an injective
  homomorphism `f : G →* G'`, read in the group algebras of the whole groups, and
  `TauCeti.brauerProjection_map_mapDomainRingHom_eq_zero_iff`: `Br_{f(P)}(f x) = 0 ↔ Br_P(x) = 0`.
* `TauCeti.brauerProjection_mapDomainRingHom_comapDomainLinearMap`: for `f : H →* G` injective with
  `C_G(P) ≤ f(H)`, `Br_P(x)` only depends on the restriction of `x` to `H`.
* `TauCeti.mapDomainRingHom_brauerProjection_map_domCongr`: `Br_{σ(P)}(σ x) = σ(Br_P(x))` for a
  group isomorphism `σ`, read in the group algebras of the whole groups;
  `TauCeti.mapDomainRingHom_brauerProjection_conj` is the case of conjugation.
* `TauCeti.brauerProjection_conj_eq_zero_iff`: `Br_{gPg⁻¹}(g x g⁻¹) = 0 ↔ Br_P(x) = 0`.
* `TauCeti.brauerProjection_map_domCongr_eq_zero_iff`: `Br_{σ(P)}(σ x) = 0 ↔ Br_P(x) = 0` for a
  group isomorphism `σ`.
* `TauCeti.brauerProjection_conj_eq_zero_iff_of_conjRepresentation_eq`: if `g x g⁻¹ = x`, for
  instance if `x` is central, then `Br_{gPg⁻¹}(x) = 0 ↔ Br_P(x) = 0`.
* `TauCeti.brauerProjection_mul`: `Br_P(x y) = Br_P(x) Br_P(y)` for `x, y ∈ R[G]^P`.
* `TauCeti.isIdempotentElem_brauerProjection`: `Br_P` sends idempotents of `R[G]^P` to idempotents.
* `MulEquiv.mapDomainRingHom_domCongr_centralizerMap`: the inclusion `R[C_G(s)] → R[G]` is natural
  in group isomorphisms.
* `TauCeti.coeff_brauerProjection_conj_of_mem_conjInvariants`: `Br_P` of an element invariant
  under conjugation by `N_G(P)`, for instance a central one, is invariant under `N_G(P)`.
* `TauCeti.smul_eq_mapDomainRingHom_brauerProjection_smul`: on a module on which the `p`-group
  `P` acts trivially, `x ∈ R[G]^P` acts as `Br_P(x)`.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, §12.5, p. 243, and
  Corollary 12.5.4, p. 246.
* J. M. Martínez, *Modular representation theory of finite groups*, course notes, Firenze 2024,
  <https://www.uv.es/jomimar8/pdfs/course%20notes.pdf>, Theorem 4.1, p. 23.
-/

public section

namespace TauCeti

open MonoidAlgebra
open scoped Pointwise

variable {R G : Type*} [CommSemiring R] [Group G]

/-- The **Brauer projection** `Br_P : R[G] → R[C_G(P)]`, which keeps the coefficients on the
centralizer of `P` and discards the others. It is linear on all of `R[G]`, and multiplicative on
`R[G]^P` when `P` is a `p`-group in characteristic `p` (`TauCeti.brauerProjection_mul`). -/
noncomputable def brauerProjection (P : Subgroup G) :
    MonoidAlgebra R G →ₗ[R] MonoidAlgebra R (Subgroup.centralizer (P : Set G)) where
  toFun := comapDomain Subtype.val Subtype.val_injective
  map_add' := comapDomain_add _ _
  map_smul' c x := by
    ext
    simp

/-- The coefficient of `Br_P(x)` at `c ∈ C_G(P)` is the coefficient of `x` at `c`. -/
@[simp]
theorem coeff_brauerProjection (P : Subgroup G) (x : MonoidAlgebra R G)
    (c : Subgroup.centralizer (P : Set G)) :
    (brauerProjection P x).coeff c = x.coeff c := by
  simp [brauerProjection]

/-- Pushing `Br_P(x)` forward along the inclusion `C_G(P) → G` keeps exactly the coefficients of
`x` on `C_G(P)`. -/
theorem coeff_mapDomainRingHom_brauerProjection (P : Subgroup G) (x : MonoidAlgebra R G) (g : G)
    [Decidable (g ∈ Subgroup.centralizer (P : Set G))] :
    (mapDomainRingHom R (Subgroup.centralizer (P : Set G)).subtype (brauerProjection P x)).coeff g =
      if g ∈ Subgroup.centralizer (P : Set G) then x.coeff g else 0 := by
  rw [mapDomainRingHom_apply, coeff_mapDomain]
  split_ifs with hg
  · simpa using Finsupp.mapDomain_apply_of_injective
      (Subgroup.centralizer (P : Set G)).subtype_injective (brauerProjection P x).coeff ⟨g, hg⟩
  · exact Finsupp.mapDomain_of_notMem_range _ _ (by simpa using hg)

/-- `Br_P(x) = 0` exactly when `x` has no nonzero coefficient on the centralizer `C_G(P)`. -/
theorem brauerProjection_eq_zero_iff {P : Subgroup G} {x : MonoidAlgebra R G} :
    brauerProjection P x = 0 ↔ ∀ c ∈ Subgroup.centralizer (P : Set G), x.coeff c = 0 := by
  constructor
  · intro h c hc
    simpa using congrArg (fun y => y.coeff ⟨c, hc⟩) h
  · intro h
    ext c
    simpa using h c c.property

/-- If `Br_P(x) ≠ 0`, then `Br_Q(x) ≠ 0` for every subgroup `Q ≤ P`, since `C_G(P) ≤ C_G(Q)`. -/
theorem brauerProjection_ne_zero_of_le {Q P : Subgroup G} (hQP : Q ≤ P) {x : MonoidAlgebra R G}
    (hx : brauerProjection P x ≠ 0) : brauerProjection Q x ≠ 0 :=
  mt (fun h ↦ brauerProjection_eq_zero_iff.2 fun c hc ↦
    brauerProjection_eq_zero_iff.1 h c (Subgroup.centralizer_le hQP hc)) hx

/-- If `x` has a nonzero coefficient at `g`, then `Br_P(x) ≠ 0` for every subgroup `P` that
centralizes `g`. -/
theorem brauerProjection_ne_zero_of_le_centralizer_singleton {P : Subgroup G} {g : G}
    (hP : P ≤ Subgroup.centralizer {g}) {x : MonoidAlgebra R G} (hx : x.coeff g ≠ 0) :
    brauerProjection P x ≠ 0 :=
  mt (fun h ↦ brauerProjection_eq_zero_iff.1 h g (Subgroup.centralizer_le hP
    (Set.subset_centralizer_centralizer (Set.mem_singleton g)))) hx

-- `simp` rewrites `mapDomainRingHom R H.subtype x` to `mapDomain Subtype.val x`. The simp lemmas on
-- the inclusion `R[C_G(P)] → R[G]` are therefore stated with `mapDomain Subtype.val`.
/-- `Br_P(x)`, read in `R[G]`, vanishes exactly when `Br_P(x)` does. -/
@[simp]
theorem mapDomain_subtypeVal_brauerProjection_eq_zero_iff {P : Subgroup G}
    {x : MonoidAlgebra R G} :
    mapDomain Subtype.val (brauerProjection P x) = 0 ↔ brauerProjection P x = 0 :=
  (mapDomain_injective Subtype.val_injective).eq_iff' (mapDomain_zero _)

-- The lemmas below on `Br` at `P.map f`, at `gPg⁻¹` and at `⊥` are not simp lemmas: `simp` rewrites
-- the coercion of these subgroups to sets inside the type `R[C_G(P)]`, so their left-hand sides are
-- not in simp normal form.
/-- **The Brauer projection under an injective homomorphism.** An injective `f : G →* G'` carries
`Br_P(x)`, read in `R[G]`, to `Br_{f(P)}(f x)`, read in `R[G']`, because `C_{G'}(f(P))` meets the
image of `f` in `f(C_G(P))`. -/
theorem mapDomainRingHom_brauerProjection_map {G' : Type*} [Group G'] {f : G →* G'}
    (hf : Function.Injective f) (P : Subgroup G) (x : MonoidAlgebra R G) :
    mapDomainRingHom R (Subgroup.centralizer (P.map f : Set G')).subtype
        (brauerProjection (P.map f) (mapDomainRingHom R f x)) =
      mapDomainRingHom R f (mapDomainRingHom R (Subgroup.centralizer (P : Set G)).subtype
        (brauerProjection P x)) := by
  let a := f.centralizerMap (Subgroup.coe_map f P).subset
  have hcomm (c : Subgroup.centralizer (P : Set G)) : f c = a c :=
    (MonoidHom.centralizerMap_apply_coe f _ c).symm
  have hrange (g : G) (hg : f g ∈ Set.range (Subtype.val :
      Subgroup.centralizer (P.map f : Set G') → G')) :
      g ∈ Set.range (Subtype.val : Subgroup.centralizer (P : Set G) → G) := by
    rw [Subtype.range_coe, SetLike.mem_coe] at hg ⊢
    rwa [← Subgroup.comap_centralizer_image_of_injective hf, Subgroup.mem_comap,
      ← Subgroup.coe_map]
  -- By definition, the Brauer projections are `comapDomain` along the inclusions of centralizers.
  have h : brauerProjection (P.map f) (mapDomainRingHom R f x) =
      mapDomainRingHom R a (brauerProjection P x) :=
    (mapDomain_comapDomain_eq_comapDomain_mapDomain Subtype.val_injective Subtype.val_injective
      hcomm hrange x).symm
  rw [h, ← RingHom.comp_apply, ← RingHom.comp_apply, ← mapDomainRingHom_comp,
    ← mapDomainRingHom_comp]
  congr 2
  exact MonoidHom.ext fun c => (hcomm c).symm

/-- For an injective homomorphism `f`, `Br_{f(P)}(f x) = 0` exactly when `Br_P(x) = 0`. For
`P ≤ N ≤ G` and `x ∈ R[N]`, the inclusion of `N` compares the Brauer projections of `x` at `P`
taken in `R[N]` and in `R[G]`. -/
theorem brauerProjection_map_mapDomainRingHom_eq_zero_iff {G' : Type*} [Group G'] {f : G →* G'}
    (hf : Function.Injective f) {P : Subgroup G} {x : MonoidAlgebra R G} :
    brauerProjection (P.map f) (mapDomainRingHom R f x) = 0 ↔ brauerProjection P x = 0 := by
  rw [← mapDomain_subtypeVal_brauerProjection_eq_zero_iff, ← Subgroup.coe_subtype,
    ← mapDomainRingHom_apply, mapDomainRingHom_brauerProjection_map hf,
    map_eq_zero_iff _ (mapDomain_injective hf), mapDomainRingHom_apply, Subgroup.coe_subtype,
    mapDomain_subtypeVal_brauerProjection_eq_zero_iff]

/-- **The Brauer projection only sees the restriction to a subgroup containing the centralizer.**
Let `f : H →* G` be injective and `P ≤ G` with `C_G(P) ≤ f(H)`. For `x ∈ R[G]`, `Br_P(x)` is the
Brauer projection of the restriction of `x` to `H`, read in `R[G]`. -/
theorem brauerProjection_mapDomainRingHom_comapDomainLinearMap {H : Type*} [Group H] (f : H →* G)
    (hf : Function.Injective f) {P : Subgroup G}
    (hP : Subgroup.centralizer (P : Set G) ≤ f.range) (x : MonoidAlgebra R G) :
    brauerProjection P (mapDomainRingHom R f (comapDomainLinearMap f hf x)) =
      brauerProjection P x := by
  ext c
  obtain ⟨h, hh⟩ := hP c.property
  rw [coeff_brauerProjection, coeff_brauerProjection, ← hh, mapDomainRingHom_apply,
    coeff_mapDomain, Finsupp.mapDomain_apply_of_injective hf, coeff_comapDomainLinearMap]

/-- The Brauer projection commutes with a change of coefficients: `Br_P(f x) = f(Br_P(x))`. -/
@[simp]
theorem brauerProjection_mapRingHom {S : Type*} [CommSemiring S] (f : R →+* S) (P : Subgroup G)
    (x : MonoidAlgebra R G) :
    brauerProjection P (mapRingHom G f x) = mapRingHom _ f (brauerProjection P x) := by
  ext c
  simp

/-- For injective `f`, `Br_P(f x) = 0` exactly when `Br_P(x) = 0`. -/
theorem brauerProjection_mapRingHom_eq_zero_iff {S : Type*} [CommSemiring S] {f : R →+* S}
    (hf : Function.Injective f) {P : Subgroup G} {x : MonoidAlgebra R G} :
    brauerProjection P (mapRingHom G f x) = 0 ↔ brauerProjection P x = 0 := by
  simp only [brauerProjection_eq_zero_iff, coeff_mapRingHom, map_eq_zero_iff f hf]

/-- `Br_1(x)`, read in `R[G]`, is `x`, since the trivial subgroup is centralized by all of `G`. -/
theorem mapDomainRingHom_brauerProjection_bot (x : MonoidAlgebra R G) :
    mapDomainRingHom R (Subgroup.centralizer ((⊥ : Subgroup G) : Set G)).subtype
      (brauerProjection ⊥ x) = x := by
  classical
  ext g
  rw [coeff_mapDomainRingHom_brauerProjection,
    ite_eq_left (by simp [Subgroup.mem_centralizer_iff])]

/-- `Br_1(x) = 0` exactly when `x = 0`. -/
theorem brauerProjection_bot_eq_zero_iff {x : MonoidAlgebra R G} :
    brauerProjection (⊥ : Subgroup G) x = 0 ↔ x = 0 := by
  rw [← mapDomain_subtypeVal_brauerProjection_eq_zero_iff, ← Subgroup.coe_subtype,
    ← mapDomainRingHom_apply, mapDomainRingHom_brauerProjection_bot]

/-- **The Brauer projection at a directed supremum.** If `Br_Q(x) ≠ 0` for every member `Q` of a
nonempty directed family `c` of subgroups, for instance of a chain, then `Br_{sSup c}(x) ≠ 0`. -/
theorem brauerProjection_sSup_ne_zero_of_directedOn {c : Set (Subgroup G)} (hne : c.Nonempty)
    (hc : DirectedOn (· ≤ ·) c) {x : MonoidAlgebra R G}
    (h : ∀ Q ∈ c, brauerProjection Q x ≠ 0) : brauerProjection (sSup c) x ≠ 0 := by
  -- The member `S` of `c` whose centralizer meets the finite support of `x` in the fewest points
  -- gives a point of the support centralizing every member of `c`.
  classical
  let F : Subgroup G → Finset G :=
    fun S => x.coeff.support.filter (· ∈ Subgroup.centralizer (S : Set G))
  have hF : ∀ {S T : Subgroup G}, S ≤ T → F T ⊆ F S := fun hST y hy => by
    simp only [F, Finset.mem_filter] at hy ⊢
    exact ⟨hy.1, Subgroup.centralizer_le (SetLike.coe_subset_coe.2 hST) hy.2⟩
  obtain ⟨S, hS, hmin⟩ := exists_minimalFor_of_wellFoundedLT (· ∈ c) (fun S => (F S).card) hne
  obtain ⟨y, hy, hyx⟩ : ∃ y ∈ Subgroup.centralizer (S : Set G), x.coeff y ≠ 0 := by
    by_contra! hy
    exact h S hS (brauerProjection_eq_zero_iff.2 hy)
  have hyS : y ∈ F S := Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hyx, hy⟩
  -- `y` centralizes every member of `c`.
  have hall : ∀ T ∈ c, y ∈ Subgroup.centralizer (T : Set G) := fun T hT => by
    obtain ⟨U, hU, hSU, hTU⟩ := hc S hS T hT
    rw [← Finset.eq_of_subset_of_card_le (hF hSU) (hmin hU (Finset.card_le_card (hF hSU)))]
      at hyS
    exact Subgroup.centralizer_le (SetLike.coe_subset_coe.2 hTU) (Finset.mem_filter.1 hyS).2
  rw [Ne, brauerProjection_eq_zero_iff]
  push Not
  refine ⟨y, Subgroup.mem_centralizer_iff.2 fun g hg => ?_, hyx⟩
  obtain ⟨T, hT, hgT⟩ := (Subgroup.mem_sSup_of_directedOn hne hc).1 hg
  exact Subgroup.mem_centralizer_iff.1 (hall T hT) g hgT

/-- **The Brauer projection under a group isomorphism.** An isomorphism `σ` carries `Br_P(x)`, read
in `R[G]`, to `Br_{σ(P)}(σ x)`, read in `R[G']`, because it carries `C_G(P)` onto
`C_{G'}(σ(P))`. -/
theorem mapDomainRingHom_brauerProjection_map_domCongr {G' : Type*} [Group G'] (σ : G ≃* G')
    (P : Subgroup G) (x : MonoidAlgebra R G) :
    mapDomainRingHom R (Subgroup.centralizer (P.map σ.toMonoidHom : Set G')).subtype
        (brauerProjection (P.map σ.toMonoidHom) (domCongr R R σ x)) =
      domCongr R R σ (mapDomainRingHom R (Subgroup.centralizer (P : Set G)).subtype
        (brauerProjection P x)) := by
  rw [domCongr_eq_mapDomainRingHom, domCongr_eq_mapDomainRingHom,
    mapDomainRingHom_brauerProjection_map σ.injective]

/-- `Br_{σ(P)}(σ x) = 0` exactly when `Br_P(x) = 0`, for a group isomorphism `σ`. -/
theorem brauerProjection_map_domCongr_eq_zero_iff {G' : Type*} [Group G'] (σ : G ≃* G')
    {P : Subgroup G} {x : MonoidAlgebra R G} :
    brauerProjection (P.map σ.toMonoidHom) (domCongr R R σ x) = 0 ↔ brauerProjection P x = 0 := by
  rw [domCongr_eq_mapDomainRingHom, brauerProjection_map_mapDomainRingHom_eq_zero_iff σ.injective]

/-- Conjugation by `g` carries the Brauer projection at `P`, read in `R[G]`, to the Brauer
projection at `gPg⁻¹`. -/
theorem mapDomainRingHom_brauerProjection_conj (g : G) (P : Subgroup G) (x : MonoidAlgebra R G) :
    mapDomainRingHom R (Subgroup.centralizer ((MulAut.conj g • P : Subgroup G) : Set G)).subtype
        (brauerProjection (MulAut.conj g • P) (conjRepresentation R G g x)) =
      conjRepresentation R G g (mapDomainRingHom R (Subgroup.centralizer (P : Set G)).subtype
        (brauerProjection P x)) := by
  rw [conjRepresentation_apply, conjRepresentation_apply, ← map_conj_eq_conj_smul,
    ← MulEquiv.toMonoidHom_eq_coe, mapDomainRingHom_brauerProjection_map_domCongr]

/-- **Conjugation and the Brauer projection.** `Br_{gPg⁻¹}(g x g⁻¹) = 0` exactly when
`Br_P(x) = 0`. -/
theorem brauerProjection_conj_eq_zero_iff (g : G) {P : Subgroup G} {x : MonoidAlgebra R G} :
    brauerProjection (MulAut.conj g • P) (conjRepresentation R G g x) = 0 ↔
      brauerProjection P x = 0 := by
  rw [conjRepresentation_apply, ← map_conj_eq_conj_smul, ← MulEquiv.toMonoidHom_eq_coe,
    brauerProjection_map_domCongr_eq_zero_iff]

/-- **The Brauer projection of a conjugation-fixed element.** If conjugation by `g` fixes `x`, for
instance if `x` is central, then `Br_{gPg⁻¹}(x) = 0` exactly when `Br_P(x) = 0`. -/
theorem brauerProjection_conj_eq_zero_iff_of_conjRepresentation_eq {g : G} {P : Subgroup G}
    {x : MonoidAlgebra R G} (hx : conjRepresentation R G g x = x) :
    brauerProjection (MulAut.conj g • P) x = 0 ↔ brauerProjection P x = 0 := by
  rw [← brauerProjection_conj_eq_zero_iff g (P := P) (x := x), hx]

/-- `Br_P` keeps a basis element `single c r` with `c ∈ C_G(P)`. -/
@[simp]
theorem brauerProjection_single_coe (P : Subgroup G) (c : Subgroup.centralizer (P : Set G))
    (r : R) : brauerProjection P (single (c : G) r) = single c r :=
  comapDomain_single_map Subtype.val Subtype.val_injective c r

/-- `Br_P` keeps a basis element `single g r` with `g ∈ C_G(P)`. -/
theorem brauerProjection_single_of_mem (P : Subgroup G) {g : G}
    (hg : g ∈ Subgroup.centralizer (P : Set G)) (r : R) :
    brauerProjection P (single g r) = single ⟨g, hg⟩ r :=
  brauerProjection_single_coe P ⟨g, hg⟩ r

/-- `Br_P` discards a basis element `single g r` with `g ∉ C_G(P)`. -/
theorem brauerProjection_single_of_notMem (P : Subgroup G) {g : G}
    (hg : g ∉ Subgroup.centralizer (P : Set G)) (r : R) :
    brauerProjection P (single g r) = 0 :=
  comapDomain_single_of_notMem_range (by simpa using hg) Subtype.val_injective

/-- `Br_P(1) = 1`, since `1 ∈ C_G(P)`. -/
@[simp]
theorem brauerProjection_one (P : Subgroup G) :
    brauerProjection P (1 : MonoidAlgebra R G) = 1 := by
  rw [one_def, one_def, ← brauerProjection_single_coe, OneMemClass.coe_one]

/-- **The Brauer projection factors through smaller subgroups.** For `Q ≤ P`, `Br_P` is `Br_Q`
followed by restriction of coefficients from `C_G(Q)` to `C_G(P) ≤ C_G(Q)`. -/
theorem brauerProjection_eq_comapDomain {Q P : Subgroup G} (hQP : Q ≤ P) (x : MonoidAlgebra R G) :
    brauerProjection P x =
      comapDomain (Subgroup.inclusion (Subgroup.centralizer_le (SetLike.coe_subset_coe.2 hQP)))
        (Subgroup.inclusion_injective _) (brauerProjection Q x) := by
  ext c
  simp

/-- **The Brauer projection is invariant under the normalizer.** If `z` is fixed by conjugation
by `H` and `n ∈ H` normalizes `P`, then `Br_P(z)` is fixed by conjugation by `n`, which acts on
`C_G(P)`. For `H = G`, so `z` is central (`TauCeti.center_le_conjInvariants`), the image of
`Z(R[G])` lies in `R[C_G(P)]^{N_G(P)}`. -/
theorem coeff_brauerProjection_conj_of_mem_conjInvariants {P H : Subgroup G}
    {z : MonoidAlgebra R G} (hz : z ∈ conjInvariants R H) {n : G} (hnH : n ∈ H)
    (hn : n ∈ Subgroup.normalizer (P : Set G)) (c : Subgroup.centralizer (P : Set G)) :
    (brauerProjection P z).coeff
        ⟨n * c * n⁻¹, (Subgroup.normal_subgroupOf_iff (Subgroup.centralizer_le_normalizer _)).1
          inferInstance (c : G) n c.property hn⟩ =
      (brauerProjection P z).coeff c := by
  rw [coeff_brauerProjection, coeff_brauerProjection]
  exact mem_conjInvariants_iff_coeff.1 hz n hnH c

/-- **The Brauer map is multiplicative.** For a `p`-subgroup `P` of a finite group `G` and `R` of
characteristic `p`, the Brauer projection is multiplicative on the elements of `R[G]` fixed by
conjugation by `P` (Webb, §12.5, p. 243, and Corollary 12.5.4, p. 246). -/
theorem brauerProjection_mul [Finite G] {p : ℕ} [Fact p.Prime] [CharP R p] {P : Subgroup G}
    (hP : IsPGroup p P) {x y : MonoidAlgebra R G} (hx : x ∈ conjInvariants R P)
    (hy : y ∈ conjInvariants R P) :
    brauerProjection P (x * y) = brauerProjection P x * brauerProjection P y := by
  classical
  have := Fintype.ofFinite G
  ext c
  have hc := Subgroup.mem_centralizer_iff.1 c.property
  rw [coeff_brauerProjection, coeff_mul_apply_left, Finsupp.sum_fintype _ _ (by simp),
    coeff_mul_apply_left, Finsupp.sum_fintype _ _ (by simp)]
  simp only [coeff_brauerProjection]
  rw [IsPGroup.sum_eq_sum_centralizer_of_nsmul_eq_zero hP
    (fun r : R => by rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]) _ fun g hg a => ?_]
  · exact Finset.sum_subtype _ (fun a => by simp)
      (fun a : G => x.coeff a * y.coeff (a⁻¹ * c)) |>.trans (Fintype.sum_congr _ _ fun a => by simp)
  · have hgc : g⁻¹ * c = c * g⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hc g hg, mul_inv_cancel_right]
    rw [(mem_conjInvariants_iff_coeff.1 hx) g hg a]
    congr 1
    rw [← (mem_conjInvariants_iff_coeff.1 hy) g hg (a⁻¹ * c)]
    congr 1
    simp only [mul_inv_rev, inv_inv, mul_assoc, hgc]

/-- For a `p`-subgroup `P` of a finite group `G` and `R` of characteristic `p`, the Brauer
projection of an idempotent of `R[G]^P` is an idempotent of `R[C_G(P)]`. -/
theorem isIdempotentElem_brauerProjection [Finite G] {p : ℕ} [Fact p.Prime] [CharP R p]
    {P : Subgroup G} (hP : IsPGroup p P) {x : MonoidAlgebra R G} (hx : x ∈ conjInvariants R P)
    (hidem : IsIdempotentElem x) : IsIdempotentElem (brauerProjection P x) := by
  rw [IsIdempotentElem, ← brauerProjection_mul hP hx hx, hidem.eq]

/-- The **Brauer homomorphism** `R[G]^P → R[C_G(P)]` of a `p`-subgroup `P` of a finite group `G`
in characteristic `p`: the restriction of the Brauer projection to the fixed points of
conjugation by `P`, multiplicative by `TauCeti.brauerProjection_mul`. -/
noncomputable def brauerHom [Finite G] {p : ℕ} [Fact p.Prime] [CharP R p] {P : Subgroup G}
    (hP : IsPGroup p P) :
    conjInvariants R P →ₐ[R] MonoidAlgebra R (Subgroup.centralizer (P : Set G)) :=
  AlgHom.ofLinearMap (brauerProjection P ∘ₗ (conjInvariants R P).val.toLinearMap)
    (by simp) fun x y => by simpa using brauerProjection_mul hP x.property y.property

/-- The Brauer homomorphism is the Brauer projection on `R[G]^P`. -/
@[simp]
theorem brauerHom_apply [Finite G] {p : ℕ} [Fact p.Prime] [CharP R p] {P : Subgroup G}
    (hP : IsPGroup p P) (x : conjInvariants R P) :
    brauerHom hP x = brauerProjection P (x : MonoidAlgebra R G) := by
  simp [brauerHom]

/-- **The Brauer projection on a module with trivial `P`-action.** Let `P` be a `p`-subgroup of a
finite group `G` and `R` a commutative semiring of characteristic `p`. On an `R[G]`-module on
which every element of `P` acts trivially, an element `x ∈ R[G]^P` acts as its Brauer projection
`Br_P(x)`, pushed forward along `C_G(P) ≤ G`: the coefficients of `x` off `C_G(P)` are constant on
the orbits of conjugation by `P`, which have size divisible by `p`, and the elements of one orbit
act alike. -/
theorem smul_eq_mapDomainRingHom_brauerProjection_smul [Finite G] {p : ℕ} [Fact p.Prime]
    [CharP R p] {P : Subgroup G} (hP : IsPGroup p P) {x : MonoidAlgebra R G}
    (hx : x ∈ conjInvariants R P) {M : Type*} [AddCommMonoid M] [Module (MonoidAlgebra R G) M]
    (hM : ∀ g ∈ P, ∀ m : M, of R G g • m = m) (m : M) :
    x • m = mapDomainRingHom R (Subgroup.centralizer (P : Set G)).subtype
      (brauerProjection P x) • m := by
  classical
  have := Fintype.ofFinite G
  -- An element `y` of `R[G]` acts on `m` as the sum of its homogeneous components.
  have hsum (y : MonoidAlgebra R G) : y • m = ∑ a, single a (y.coeff a) • m := by
    conv_lhs => rw [← sum_coeff_single y]
    rw [Finsupp.sum_fintype _ _ (by simp), Finset.sum_smul]
  have hp (n : M) : p • n = 0 := by
    rw [← Nat.cast_smul_eq_nsmul (MonoidAlgebra R G), natCast_def, CharP.cast_eq_zero, single_zero,
      zero_smul]
  rw [hsum, hsum, IsPGroup.sum_eq_sum_centralizer_of_nsmul_eq_zero hP hp _ fun g hg a => ?_]
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [coeff_mapDomainRingHom_brauerProjection]
    split_ifs <;> simp
  · -- Conjugation by `g ∈ P` fixes the coefficient of `x` and the action on `m`.
    have hconj : single (g * a * g⁻¹) (x.coeff a) =
        of R G g * single a (x.coeff a) * of R G g⁻¹ := by
      simp [of_apply, single_mul_single]
    rw [(mem_conjInvariants_iff_coeff.1 hx) g hg a, hconj, mul_smul, mul_smul, hM _ (inv_mem hg),
      hM g hg]

/-! ### The Brauer projection and the inclusion of the centralizer -/

/-- The Brauer projection is a retraction of the inclusion `R[C_G(P)] → R[G]`. -/
@[simp]
theorem brauerProjection_mapDomain_subtypeVal (P : Subgroup G)
    (x : MonoidAlgebra R (Subgroup.centralizer (P : Set G))) :
    brauerProjection P (mapDomain Subtype.val x) = x :=
  -- By definition, `Br_P` is `comapDomain` along the inclusion of the centralizer.
  comapDomain_mapDomain Subtype.val Subtype.val_injective x

/-- For `Q ≤ P`, projecting to `C_G(Q)` first does not change the Brauer projection to
`C_G(P) ≤ C_G(Q)`. -/
@[simp]
theorem brauerProjection_mapDomain_subtypeVal_brauerProjection {Q P : Subgroup G} (hQP : Q ≤ P)
    (x : MonoidAlgebra R G) :
    brauerProjection P (mapDomain Subtype.val (brauerProjection Q x)) = brauerProjection P x := by
  rw [brauerProjection_eq_comapDomain hQP, brauerProjection_mapDomain_subtypeVal,
    ← brauerProjection_eq_comapDomain hQP]

/-- Conjugation by `g ∈ P` does not change the Brauer projection at `P`, as `g` commutes with
`C_G(P)`. -/
@[simp]
theorem brauerProjection_conjRepresentation_of_mem {P : Subgroup G} {g : G} (hg : g ∈ P)
    (x : MonoidAlgebra R G) :
    brauerProjection P (conjRepresentation R G g x) = brauerProjection P x := by
  ext c
  rw [coeff_brauerProjection, coeff_brauerProjection, coeff_conjRepresentation, mul_assoc,
    ← Subgroup.mem_centralizer_iff.1 c.property g hg, inv_mul_cancel_left]

/-- **The inclusion of a centralizer is natural.** For an isomorphism `σ : G ≃* G'` and `t = σ(s)`,
the inclusions `R[C_G(s)] → R[G]` and `R[C_{G'}(t)] → R[G']` are intertwined by the isomorphisms
that `σ` induces. -/
theorem _root_.MulEquiv.mapDomainRingHom_domCongr_centralizerMap {G' : Type*} [Group G']
    (σ : G ≃* G') {s : Set G} {t : Set G'} (h : σ '' s = t)
    (x : MonoidAlgebra R (Subgroup.centralizer s)) :
    mapDomainRingHom R (Subgroup.centralizer t).subtype
        (domCongr R R (σ.centralizerMap h) x) =
      domCongr R R σ (mapDomainRingHom R (Subgroup.centralizer s).subtype x) := by
  rw [domCongr_eq_mapDomainRingHom, domCongr_eq_mapDomainRingHom, ← RingHom.comp_apply,
    ← RingHom.comp_apply, ← mapDomainRingHom_comp, ← mapDomainRingHom_comp]
  congr 2
  exact MonoidHom.ext fun c => MulEquiv.centralizerMap_apply_coe _ h c

/-- For `H ≤ N_G(P)` and `x ∈ R[G]^H`, the Brauer projection `Br_P(x)`, read in `R[G]`, is again
fixed by conjugation by `H`. -/
theorem mapDomainRingHom_brauerProjection_mem_conjInvariants {P H : Subgroup G}
    (hH : H ≤ Subgroup.normalizer (P : Set G)) {x : MonoidAlgebra R G}
    (hx : x ∈ conjInvariants R H) :
    mapDomainRingHom R (Subgroup.centralizer (P : Set G)).subtype (brauerProjection P x) ∈
      conjInvariants R H := by
  refine mem_conjInvariants_iff.2 fun g hg => ?_
  have hP : MulAut.conj g • P = P :=
    (map_conj_eq_conj_smul g P).symm.trans (Subgroup.mem_normalizer_iff_map_conj_eq.1 (hH hg))
  rw [← mapDomainRingHom_brauerProjection_conj, mem_conjInvariants_iff.1 hx g hg, hP]

/-- The Brauer projection at `P` of an element fixed by conjugation by `C_G(P)`, for instance of a
central element, is central in `R[C_G(P)]`. -/
theorem brauerProjection_mem_center {P : Subgroup G} {x : MonoidAlgebra R G}
    (hx : x ∈ conjInvariants R (Subgroup.centralizer (P : Set G))) :
    brauerProjection P x ∈ Subalgebra.center R (MonoidAlgebra R (Subgroup.centralizer
      (P : Set G))) := by
  rw [← conjInvariants_top, mem_conjInvariants_iff_coeff]
  intro h _ c
  simpa using mem_conjInvariants_iff_coeff.1 hx h h.property c

end TauCeti
