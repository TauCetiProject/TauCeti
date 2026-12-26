/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.RelativeNorm
public import TauCeti.RepresentationTheory.Smooth.LevelSystem.Colimit
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import TauCeti.Algebra.Module.NatInt

/-!
# Level systems with traces, and descent from infinite level

In many towers of spaces with an action of a locally profinite group, for example those of local
shtuka spaces, the transition map from level `K` to level `L` for `K ≤ L` is a finite étale covering
of degree `[L : K]`, and a torsor under `L / K` when `K` is normal in `L`. The cohomology of such a
tower has trace maps `tr : F(K) → F(L)`, besides the pullbacks `pull : F(L) → F(K)`. A *trace*
on a level system `F` is a family of such maps which is transitive, commutes with translation by the
elements of `G`, and satisfies

* `tr (pull x) = [L : K] x`;
* `pull (tr x) = ∑_{γ ∈ L / K} γ x` when `L` normalizes `K`.

If the pro-order of `K` is invertible in the coefficient ring `A`, for example if `K` is pro-`p` and
`p` is invertible in `A`, then a trace shows that no information is lost at infinite level: the
canonical map `F(K) → (F_∞)^K` is an isomorphism. Under this isomorphism the trace is the relative
norm `∑_{γ ∈ L / K} γ` of the representation `F_∞`.

## Main definitions

* `TauCeti.LevelSystem.Trace F`: a trace on the level system `F`.
* `TauCeti.LevelSystem.Trace.average`: the averaging operator `[L : K]⁻¹ pull ∘ tr` on `F(K)`.
* `TauCeti.LevelSystem.Trace.levelEquivInvariants`: the isomorphism `F(K) ≃ (F_∞)^K`.

## Main results

* `TauCeti.LevelSystem.Trace.pull_injective`: `F(L) → F(K)` is injective when `[L : K]` is
  invertible in `A`.
* `TauCeti.LevelSystem.Trace.average_apply_eq_smul_relNorm`: if `L` normalizes `K`, then
  `average` is `[L : K]⁻¹ ∑_{γ ∈ L / K} γ`.
* `TauCeti.LevelSystem.Trace.isProj_average`: when `[L : K]` is invertible, `average` is a
  projection onto the image of `F(L)`.
* `TauCeti.LevelSystem.Trace.mem_range_pull_iff`: if moreover `L` normalizes `K`, the image of
  `F(L)` in `F(K)` consists of the vectors fixed by `L`.
* `TauCeti.LevelSystem.Trace.toColimit_injective`,
  `TauCeti.LevelSystem.Trace.range_toColimit`,
  `TauCeti.LevelSystem.Trace.toColimitInvariants_bijective`: when the pro-order of `K` is
  invertible, `F(K)` maps isomorphically onto the `K`-fixed vectors of `F_∞`.
* `TauCeti.LevelSystem.Trace.toColimit_tr`: for `K ≤ L`, when the pro-order of `K` is invertible,
  the image in `F_∞` of the trace of `x ∈ F(K)` is the relative norm `∑_{γ ∈ L / K} γ x`.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, §IX.3,
  pp. 324–326.
* P. Scholze, J. Weinstein, *Berkeley Lectures on p-adic Geometry*, Annals of Mathematics Studies
  207 (2020), §23.3, between Proposition 23.3.1 and Corollary 23.3.2, p. 219, and after Corollary
  23.5.3, p. 224, for the trace and pullback identities and the averaging idempotent.
-/

public noncomputable section

open CategoryTheory Opposite

universe w u v

namespace TauCeti

namespace LevelSystem

section Ring

variable {A : Type u} [Ring A] {G : Type v} [Group G] [TopologicalSpace G]

/-- The map `F(K) → F_∞` commutes with relative norms: for a subgroup `L` normalizing `K`, it is
equivariant for the actions of `L` on `F(K)` and on `F_∞`. -/
theorem toColimit_relNorm [SeparatelyContinuousMul G] (F : LevelSystem.{w} A G)
    {K : CompactOpenSubgroup G} {L : Subgroup G}
    (hn : L ≤ Subgroup.normalizer (K.toSubgroup : Set G)) (H : Subgroup L) [Fintype (L ⧸ H)]
    (x : F.level K) :
    F.toColimit K
        (Representation.relNorm ((F.normalizerRep K).comp (Subgroup.inclusion hn)) H x) =
      Representation.relNorm (F.colimitRep.comp L.subtype) H (F.toColimit K x) := by
  let f := (F.toColimit K).intertwiningMap_of_isIntertwiningMap
    ((F.normalizerRep K).comp (Subgroup.inclusion hn)) (F.colimitRep.comp L.subtype)
    fun l y ↦ F.toColimit_normalizerRep (Subgroup.inclusion hn l) y
  -- By definition, the linear map underlying `f` is `F.toColimit K`.
  exact f.map_relNorm H x

/-- A **trace** on a level system `F`: maps `F(K) → F(L)` for `K ≤ L`, in the direction opposite to
the pullback maps, with the formal properties of the trace maps of a tower of finite étale coverings
of degree `[L : K]` which are torsors under `L / K` for `K` normal in `L`. The formula
for the pullback of a trace is only required when `L` normalizes `K`; for other `K` of invertible
pro-order the corresponding formula in `F_∞` is `Trace.toColimit_tr`. -/
structure Trace (F : LevelSystem.{w} A G) where
  /-- The trace map `F(K) → F(L)` for `K ≤ L`. -/
  tr {K L : CompactOpenSubgroup G} (h : K ≤ L) : F.level K →ₗ[A] F.level L
  /-- The trace is transitive. -/
  tr_tr {K L M : CompactOpenSubgroup G} (h : K ≤ L) (h' : L ≤ M) (x : F.level K) :
    tr h' (tr h x) = tr (h.trans h') x
  /-- The trace commutes with translation by the elements of `G`. -/
  tr_res {K L K' L' : CompactOpenSubgroup G} (h : K ≤ L) (h' : K' ≤ L') (g : G)
    (hK : ∀ k, k ∈ K' ↔ g⁻¹ * k * g ∈ K) (hL : ∀ k, k ∈ L' ↔ g⁻¹ * k * g ∈ L) (x : F.level K) :
    tr h' (F.res g (fun k ↦ (hK k).1) x) = F.res g (fun k ↦ (hL k).1) (tr h x)
  /-- The trace of a pullback is multiplication by the index. -/
  tr_pull {K L : CompactOpenSubgroup G} (h : K ≤ L) (x : F.level L) :
    tr h (F.pull h x) = K.toSubgroup.relIndex L.toSubgroup • x
  /-- The pullback of a trace is the sum of the translates, for `K` normalized by `L`. -/
  pull_tr {K L : CompactOpenSubgroup G} (h : K ≤ L)
    (hn : L.toSubgroup ≤ Subgroup.normalizer (K.toSubgroup : Set G))
    [Fintype (L.toSubgroup ⧸ K.toSubgroup.subgroupOf L.toSubgroup)] (x : F.level K) :
    F.pull h (tr h x) = Representation.relNorm
      ((F.normalizerRep K).comp (Subgroup.inclusion hn)) (K.toSubgroup.subgroupOf L.toSubgroup) x

attribute [simp] Trace.tr_tr Trace.tr_pull

namespace Trace

variable {F : LevelSystem.{w} A G} (T : F.Trace) {K L : CompactOpenSubgroup G}

/-- Two traces on a level system agree if their trace maps agree on the elements of every level. -/
@[ext]
theorem ext {T T' : F.Trace}
    (h : ∀ ⦃K L : CompactOpenSubgroup G⦄ (h : K ≤ L) (x : F.level K), T.tr h x = T'.tr h x) :
    T = T' := by
  cases T
  cases T'
  congr 1
  funext K L hKL
  exact LinearMap.ext (h hKL)

/-- The trace from a level to itself is the identity. -/
@[simp]
theorem tr_self (h : K ≤ K) : T.tr h = .id := by
  ext x
  simpa using T.tr_pull h x

/-- When `[L : K]` is invertible, its inverse times the trace retracts the pullback. -/
theorem inverse_relIndex_smul_tr_pull (h : K ≤ L)
    (hu : IsUnit (K.toSubgroup.relIndex L.toSubgroup : A)) (x : F.level L) :
    Ring.inverse (K.toSubgroup.relIndex L.toSubgroup : A) • T.tr h (F.pull h x) = x := by
  rw [T.tr_pull, Ring.inverse_natCast_smul_nsmul hu]

include T in
/-- The pullback `F(L) → F(K)` is injective when `[L : K]` is invertible. -/
theorem pull_injective (h : K ≤ L) (hu : IsUnit (K.toSubgroup.relIndex L.toSubgroup : A)) :
    Function.Injective (F.pull h) :=
  Function.HasLeftInverse.injective
    ⟨fun y ↦ Ring.inverse (K.toSubgroup.relIndex L.toSubgroup : A) • T.tr h y,
      T.inverse_relIndex_smul_tr_pull h hu⟩

include T in
/-- When `[L : K]` is invertible and `L` normalizes `K`, the image of `F(L)` in `F(K)` consists of
the vectors fixed by `L`. -/
theorem mem_range_pull_iff (h : K ≤ L) (hu : IsUnit (K.toSubgroup.relIndex L.toSubgroup : A))
    (hn : L.toSubgroup ≤ Subgroup.normalizer (K.toSubgroup : Set G)) {x : F.level K} :
    x ∈ LinearMap.range (F.pull h) ↔
      ∀ l : L.toSubgroup, F.normalizerRep K (Subgroup.inclusion hn l) x = x := by
  refine ⟨?_, fun hx ↦
    ⟨Ring.inverse (K.toSubgroup.relIndex L.toSubgroup : A) • T.tr h x, ?_⟩⟩
  · rintro ⟨y, rfl⟩ l
    simp only [normalizerRep_apply, res_res, Subgroup.coe_inclusion, mul_one]
    exact congr($(res_congr (g := (l : G)) (g' := 1) (by simp) _) y)
  · obtain h0 | h0 := eq_or_ne (K.toSubgroup.relIndex L.toSubgroup) 0
    · have : Subsingleton A := by simpa [h0, isUnit_zero_iff, subsingleton_iff_zero_eq_one] using hu
      have := Module.subsingleton A (F.level K)
      exact Subsingleton.elim _ _
    have : (K.toSubgroup.subgroupOf L.toSubgroup).FiniteIndex := ⟨h0⟩
    have := Fintype.ofFinite (L.toSubgroup ⧸ K.toSubgroup.subgroupOf L.toSubgroup)
    rw [map_smul, T.pull_tr h hn,
      Representation.relNorm_apply_of_forall_apply_eq _ hx]
    exact Ring.inverse_natCast_smul_nsmul hu x

section Descent

variable [SeparatelyContinuousMul G]

include T in
/-- When the pro-order of `K` is invertible in `A`, the map `F(K) → F_∞` is injective. -/
theorem toColimit_injective (hK : HasUnitProOrder A K.toSubgroup) :
    Function.Injective (F.toColimit K) := fun _ _ hxy ↦
  let ⟨N, h, H⟩ := toColimit_eq_toColimit_iff.1 hxy
  T.pull_injective h (HasUnitProOrder.isUnit_relIndex_openSubgroup (K := K.toOpenSubgroup) hK
    K.isCompact N.toOpenSubgroup) H

/-- The trace is the relative norm on `F_∞`: for `K ≤ L` such that the pro-order of `K` is
invertible in `A`, the image of `tr x` in `F_∞` is `∑_{γ ∈ L / K} γ x`. -/
theorem toColimit_tr (hK : HasUnitProOrder A K.toSubgroup) (h : K ≤ L)
    [Fintype (L.toSubgroup ⧸ K.toSubgroup.subgroupOf L.toSubgroup)] (x : F.level K) :
    F.toColimit L (T.tr h x) = Representation.relNorm (F.colimitRep.comp L.toSubgroup.subtype)
      (K.toSubgroup.subgroupOf L.toSubgroup) (F.toColimit K x) := by
  obtain ⟨N, hNK, hNL, hconj⟩ := L.exists_le_conj_smul_eq K.toOpenSubgroup
  have hn : L.toSubgroup ≤ Subgroup.normalizer (N.toSubgroup : Set G) := fun l hl ↦
    ContinuousAut.conj_smul_compactOpenSubgroup_eq_self_iff_mem_normalizer.1 (hconj l hl)
  have := Fintype.ofFinite (L.toSubgroup ⧸ N.toSubgroup.subgroupOf L.toSubgroup)
  have hu := HasUnitProOrder.isUnit_relIndex_openSubgroup (K := K.toOpenSubgroup) hK K.isCompact
    N.toOpenSubgroup
  -- It suffices to compare after multiplication by the unit `[K : N]`, which turns `tr x` into the
  -- trace of `pull x` from `N`, and the relative norm over `L / K` into the one over `L / N`.
  rw [← hu.smul_left_cancel, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  have hfix (k : K.toSubgroup.subgroupOf L.toSubgroup) :
      F.colimitRep.comp L.toSubgroup.subtype k (F.toColimit K x) = F.toColimit K x :=
    F.colimitRep_toColimit_of_mem k.property x
  have hle : N.toSubgroup.subgroupOf L.toSubgroup ≤ K.toSubgroup.subgroupOf L.toSubgroup :=
    Subgroup.comap_mono hNK
  calc N.toSubgroup.relIndex K.toSubgroup • F.toColimit L (T.tr h x)
      = F.toColimit L (T.tr hNL (F.pull hNK x)) := by
        rw [← map_nsmul, ← map_nsmul, ← T.tr_pull hNK, T.tr_tr]
    _ = F.toColimit N (Representation.relNorm ((F.normalizerRep N).comp (Subgroup.inclusion hn))
          (N.toSubgroup.subgroupOf L.toSubgroup) (F.pull hNK x)) := by
        rw [← T.pull_tr hNL hn, F.toColimit_pull]
    _ = Representation.relNorm (F.colimitRep.comp L.toSubgroup.subtype)
          (N.toSubgroup.subgroupOf L.toSubgroup) (F.toColimit K x) := by
        rw [← F.toColimit_pull hNK, F.toColimit_relNorm hn]
    _ = _ := by
        rw [Representation.relNorm_apply_eq_relIndex_nsmul_relNorm_apply _ hle hfix,
          Subgroup.relIndex_subgroupOf h]

end Descent

end Trace

end Ring

section CommRing

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  {F : LevelSystem.{w} A G} (T : F.Trace) {K L : CompactOpenSubgroup G}

namespace Trace

/-- The averaging operator `[L : K]⁻¹ pull ∘ tr` on `F(K)`, for `K ≤ L`. It is only meaningful when
`[L : K]` is invertible in `A`, and is zero otherwise. -/
def average (h : K ≤ L) : F.level K →ₗ[A] F.level K :=
  Ring.inverse (K.toSubgroup.relIndex L.toSubgroup : A) • F.pull h ∘ₗ T.tr h

theorem average_apply (h : K ≤ L) (x : F.level K) :
    T.average h x =
      F.pull h (Ring.inverse (K.toSubgroup.relIndex L.toSubgroup : A) • T.tr h x) := by
  simp [average]

/-- When `L` normalizes `K`, the averaging operator is the average `[L : K]⁻¹ ∑_{γ ∈ L / K} γ x` of
the translates of `x`. -/
theorem average_apply_eq_smul_relNorm (h : K ≤ L)
    (hn : L.toSubgroup ≤ Subgroup.normalizer (K.toSubgroup : Set G))
    [Fintype (L.toSubgroup ⧸ K.toSubgroup.subgroupOf L.toSubgroup)] (x : F.level K) :
    T.average h x = Ring.inverse (K.toSubgroup.relIndex L.toSubgroup : A) •
      Representation.relNorm ((F.normalizerRep K).comp (Subgroup.inclusion hn))
        (K.toSubgroup.subgroupOf L.toSubgroup) x := by
  rw [average_apply, map_smul, T.pull_tr h hn]

/-- When `[L : K]` is invertible, the averaging operator is a projection of `F(K)` onto the image of
`F(L)`; in particular it is idempotent. -/
theorem isProj_average (h : K ≤ L) (hu : IsUnit (K.toSubgroup.relIndex L.toSubgroup : A)) :
    LinearMap.IsProj (LinearMap.range (F.pull h)) (T.average h) where
  map_mem x := ⟨_, (T.average_apply h x).symm⟩
  map_id := by
    rintro _ ⟨x, rfl⟩
    rw [average_apply, T.inverse_relIndex_smul_tr_pull h hu]

variable [SeparatelyContinuousMul G]

include T in
/-- When the pro-order of `K` is invertible in `A`, the image of `F(K)` in `F_∞` consists of the
vectors fixed by `K`. -/
theorem range_toColimit (hK : HasUnitProOrder A K.toSubgroup) :
    LinearMap.range (F.toColimit K) =
      Representation.invariants (F.colimitRep.comp K.toSubgroup.subtype) := by
  refine le_antisymm ?_ fun z hz ↦ ?_
  · rintro _ ⟨x, rfl⟩ k
    exact F.colimitRep_toColimit_of_mem k.property x
  · -- Represent `z` at a level `N ≤ K` normalized by `K`.
    obtain ⟨N', -, x, rfl⟩ := F.exists_le_toColimit_eq K z
    obtain ⟨N, hN', hNK, hconj⟩ := K.exists_le_conj_smul_eq N'.toOpenSubgroup
    have hn : K.toSubgroup ≤ Subgroup.normalizer (N.toSubgroup : Set G) := fun k hk ↦
      ContinuousAut.conj_smul_compactOpenSubgroup_eq_self_iff_mem_normalizer.1 (hconj k hk)
    have hN : HasUnitProOrder A N.toSubgroup :=
      HasUnitProOrder.mono_openSubgroup (K := K.toOpenSubgroup) (H := N.toOpenSubgroup) hK
        K.isCompact hNK
    have hu := HasUnitProOrder.isUnit_relIndex_openSubgroup (K := K.toOpenSubgroup) hK K.isCompact
      N.toOpenSubgroup
    -- There `K` already fixes it, because `F(N)` embeds in `F_∞`. So it comes from `F(K)`.
    obtain ⟨y, hy⟩ := (T.mem_range_pull_iff hNK hu hn
      (x := F.pull hN' x)).2 fun k ↦ T.toColimit_injective hN <| by
        rw [F.toColimit_normalizerRep, F.toColimit_pull]
        exact hz k
    exact ⟨y, by rw [← F.toColimit_pull hNK, hy, F.toColimit_pull]⟩

include T in
/-- When the pro-order of `K` is invertible in `A`, the canonical map from `F(K)` to the
`K`-invariants of `F_∞` is bijective. -/
theorem toColimitInvariants_bijective (hK : HasUnitProOrder A K.toSubgroup) :
    Function.Bijective (F.toColimitInvariants K) := by
  refine ⟨fun x y h ↦ T.toColimit_injective hK (by simpa using congr(($h : F.Colimit))),
    fun z ↦ ?_⟩
  obtain ⟨x, hx⟩ := (T.range_toColimit hK).ge z.property
  exact ⟨x, Subtype.ext ((F.coe_toColimitInvariants x).trans hx)⟩

/-- **Descent from infinite level.** For a level system with a trace and a level `K` whose pro-order
is invertible in `A`, for example a pro-`p` group with `p` invertible in `A`, the canonical map
from `F(K)` to the `K`-invariants of `F_∞` is an isomorphism. -/
def levelEquivInvariants (hK : HasUnitProOrder A K.toSubgroup) :
    F.level K ≃ₗ[A] Representation.invariants (F.colimitRep.comp K.toSubgroup.subtype) :=
  .ofBijective (F.toColimitInvariants K) (T.toColimitInvariants_bijective hK)

/-- The descent isomorphism is the canonical map from `F(K)` to the `K`-invariants of `F_∞`. -/
theorem levelEquivInvariants_toLinearMap (hK : HasUnitProOrder A K.toSubgroup) :
    (T.levelEquivInvariants hK).toLinearMap = F.toColimitInvariants K :=
  (rfl)

@[simp]
theorem coe_levelEquivInvariants (hK : HasUnitProOrder A K.toSubgroup) (x : F.level K) :
    (T.levelEquivInvariants hK x : F.Colimit) = F.toColimit K x := by
  rw [← LinearEquiv.coe_toLinearMap, T.levelEquivInvariants_toLinearMap,
    F.coe_toColimitInvariants]

@[simp]
theorem levelEquivInvariants_symm_toColimitInvariants (hK : HasUnitProOrder A K.toSubgroup)
    (x : F.level K) : (T.levelEquivInvariants hK).symm (F.toColimitInvariants K x) = x := by
  rw [← T.levelEquivInvariants_toLinearMap hK, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply]

/-- The inverse of the descent isomorphism sends a `K`-fixed vector `z` of `F_∞` to the element of
`F(K)` whose image in `F_∞` is `z`. -/
@[simp]
theorem toColimit_levelEquivInvariants_symm_apply (hK : HasUnitProOrder A K.toSubgroup)
    (z : Representation.invariants (F.colimitRep.comp K.toSubgroup.subtype)) :
    F.toColimit K ((T.levelEquivInvariants hK).symm z) = z := by
  rw [← T.coe_levelEquivInvariants hK, LinearEquiv.apply_symm_apply]

end Trace

end CommRing

end LevelSystem

end TauCeti
