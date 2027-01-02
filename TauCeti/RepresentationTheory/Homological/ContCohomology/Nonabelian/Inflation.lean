/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.OfQuotient
public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Basic
public import TauCeti.Topology.Algebra.Group.Quotient.Basic
import TauCeti.GroupTheory.GroupAction.FixedPoints

/-!
# Inflation in continuous nonabelian first cohomology

Let `N` be a normal subgroup of a topological group `G` acting on a topological group `A`. The
quotient `G ⧸ N`, with the quotient topology, acts on the fixed points `Aᴺ`, and **inflation**

`H¹(G ⧸ N, Aᴺ) → H¹(G, A)`

is the map induced by the compatible pair formed by the projection `G → G ⧸ N` and the inclusion
`Aᴺ ↪ A`. This file proves the nonabelian inflation–restriction sequence

`1 → H¹(G ⧸ N, Aᴺ) → H¹(G, A) → H¹(N, A)`,

an exact sequence of pointed sets: inflation is injective, and a class restricts to the base
point of `H¹(N, A)` exactly when it is inflated. Inflation therefore identifies `H¹(G ⧸ N, Aᴺ)`
with the fibre of restriction over the base point. At the level of cocycles, descent identifies the
cocycles of `G` trivial on `N` with the cocycles of `G ⧸ N` valued in `Aᴺ`.

For `G` compact and `A` discrete this gives the reduction of `H¹(G, A)` to finite quotients:
every class is inflated from `G ⧸ U` for an open normal subgroup `U`, and `G ⧸ U` is finite.
Finitely many classes, with possibly different discrete coefficient groups, are inflated from a
common such quotient.
Together with the injectivity of inflation, `H¹(G, A)` is the union of the injective images of
the sets `H¹(G ⧸ U, Aᵁ)`. For a profinite Galois group this is the reduction of continuous Galois
cohomology to the cohomology of finite Galois extensions. The transition maps between the finite
levels and the resulting colimit statement are in
`TauCeti/RepresentationTheory/Homological/ContCohomology/Nonabelian/FiniteQuotient/Basic.lean`.

The key construction is `TauCeti.NonabelianH1.Cocycle.descend`: a cocycle trivial on `N` is
constant on the cosets of `N`, takes values in `Aᴺ`, and so descends to a cocycle of `G ⧸ N`.
For `M ≤ N`, refinement to `G ⧸ M` combines pullback along `G ⧸ M → G ⧸ N` with
`Aᴺ ↪ Aᴹ`. The elementary representative calculation gives compatibility with inflation;
injectivity of inflation then gives the identity, composition, and injectivity laws on classes.

## Main definitions

* `TauCeti.NonabelianH1.infl`: inflation `H¹(G ⧸ N, Aᴺ) → H¹(G, A)`.
* `TauCeti.NonabelianH1.transition`: refinement from `G ⧸ N` to `G ⧸ M` for `M ≤ N`.
* `TauCeti.NonabelianH1.Cocycle.descend`: the cocycle of `G ⧸ N` with values in `Aᴺ` induced by a
  cocycle trivial on `N`.
* `TauCeti.NonabelianH1.Cocycle.descendEquiv`: descent as a bijection from the cocycles trivial
  on `N`, with inverse inflation.
* `TauCeti.NonabelianH1.inflNeutralEquiv`: inflation as a bijection from `H¹(G ⧸ N, Aᴺ)` onto the
  classes of `H¹(G, A)` restricting to the base point of `H¹(N, A)`.

## Main results

* `TauCeti.NonabelianH1.map_injective_of_surjective` and
  `TauCeti.NonabelianH1.Cocycle.exists_map_eq`: for a compatible pair `G' → G`, `A → A'` that is
  isomorphic to the pair of `G ⧸ N` and `Aᴺ`, inflation is injective, and a cocycle trivial on the
  kernel of `G' → G` is induced by a cocycle of `G`. No continuity of the multiplication of `A'` or
  of the action on `A'` is needed.
* `TauCeti.NonabelianH1.res_ker_map`: for every compatible pair `G' → G`, `A → A'`, a class induced
  from `H¹(G, A)` restricts to the base point on the kernel of `G' → G`.
* `TauCeti.NonabelianH1.mem_range_map_iff_res_ker_eq_one`: if the multiplication of `A'` and the
  action of `G'` on `A'` are continuous, the image of inflation is the kernel of restriction.
* `TauCeti.NonabelianH1.infl_injective`: inflation is injective; in particular it reflects the
  base point (`TauCeti.NonabelianH1.infl_eq_one_iff`).
* `TauCeti.NonabelianH1.infl_transition`: inflation commutes with refinement.
* `TauCeti.NonabelianH1.res_eq_one_iff`: a class restricts to the base point exactly when it is
  inflated.
* `TauCeti.NonabelianH1.exists_mem_range_infl`: for `G` compact and `A` discrete, every class is
  inflated from the quotient by an open normal subgroup.
* `TauCeti.NonabelianH1.Cocycle.exists_openNormalSubgroup_forall_apply_eq_one`: for `G` compact,
  finitely many cocycles with discrete coefficients are trivial on one open normal subgroup.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, I.2.2 and I.5.8.
-/

public section

namespace TauCeti

namespace NonabelianH1

variable {G A : Type*} [Group G] [TopologicalSpace G] [Group A] [TopologicalSpace A]
  [MulDistribMulAction G A]

variable (N : Subgroup G) [N.Normal]

/-- The projection `G → G ⧸ N` and the inclusion `Aᴺ ↪ A` form a compatible pair. -/
theorem subgroupSubtype_quotientMk_smul (g : G) (a : FixedPoints.subgroup N A) :
    ContinuousMonoidHom.subgroupSubtype _ (QuotientTopGroup.mk N g • a) =
      g • ContinuousMonoidHom.subgroupSubtype _ a := by
  simpa only [QuotientTopGroup.mk_apply,
    ContinuousMonoidHom.subgroupSubtype_apply] using coe_quotient_smul_fixedPoints_subgroup g a

/-- **Inflation** `H¹(G ⧸ N, Aᴺ) → H¹(G, A)`: the map induced by the projection `G → G ⧸ N` and the
inclusion of the fixed points `Aᴺ ↪ A`. -/
def infl : NonabelianH1 (G ⧸ N) (FixedPoints.subgroup N A) → NonabelianH1 G A :=
  map (QuotientTopGroup.mk N) (ContinuousMonoidHom.subgroupSubtype _)
    (subgroupSubtype_quotientMk_smul N)

/-- Inflation composes a representing cocycle with the projection `G → G ⧸ N`. -/
theorem infl_mk (f : Cocycle (G ⧸ N) (FixedPoints.subgroup N A)) :
    infl N (mk f) =
      mk (f.map (QuotientTopGroup.mk N) (ContinuousMonoidHom.subgroupSubtype _)
        (subgroupSubtype_quotientMk_smul N)) :=
  map_mk _ _ _ f

/-- Inflation preserves the base point. -/
@[simp]
theorem infl_one : infl N (1 : NonabelianH1 (G ⧸ N) (FixedPoints.subgroup N A)) = 1 :=
  map_one _ _ _

namespace Cocycle

variable {N} {f : Cocycle G A}

omit [N.Normal] in
/-- A cocycle trivial on `N` is constant on the cosets `g * N`. -/
theorem apply_mul_of_mem (hf : ∀ n ∈ N, f n = 1) (g : G) {n : G} (hn : n ∈ N) :
    f (g * n) = f g := by
  rw [f.apply_mul, hf n hn, smul_one, mul_one]

/-- A cocycle trivial on `N` takes values fixed by `N`. -/
theorem smul_apply_of_mem (hf : ∀ n ∈ N, f n = 1) (g : G) {n : G} (hn : n ∈ N) :
    n • f g = f g := by
  have hconj : g⁻¹ * n * g ∈ N := by
    simpa using ‹N.Normal›.conj_mem n hn g⁻¹
  calc n • f g = f (n * g) := by rw [f.apply_mul, hf n hn, one_mul]
    _ = f (g * (g⁻¹ * n * g)) := by group
    _ = f g := apply_mul_of_mem hf g hconj

variable (N)

/-- The cocycle of `G ⧸ N` with values in `Aᴺ` induced by a cocycle `f` of `G` trivial on `N`:
`f` is constant on the cosets of `N` and takes values in `Aᴺ`. -/
def descend (f : Cocycle G A) (hf : ∀ n ∈ N, f n = 1) :
    Cocycle (G ⧸ N) (FixedPoints.subgroup N A) where
  toFun q := Quotient.liftOn' q
    (fun g ↦ (⟨f g, fun n ↦ smul_apply_of_mem hf g n.property⟩ : FixedPoints.subgroup N A))
    fun g g' hgg' ↦ Subtype.ext <| by
      rw [QuotientGroup.leftRel_apply] at hgg'
      simpa using (apply_mul_of_mem hf g hgg').symm
  continuous_toFun := (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr <|
    f.continuous.subtype_mk _
  map_mul' q q' := by
    induction q using QuotientGroup.induction_on with | H g =>
    induction q' using QuotientGroup.induction_on with | H g' =>
    exact Subtype.ext (f.apply_mul g g')

@[simp]
theorem coe_descend_apply (hf : ∀ n ∈ N, f n = 1) (g : G) :
    (f.descend N hf (g : G ⧸ N) : A) = f g :=
  (rfl)

/-- Inflating the descended cocycle recovers the original cocycle. -/
@[simp]
theorem map_descend (hf : ∀ n ∈ N, f n = 1) :
    (f.descend N hf).map (QuotientTopGroup.mk N)
      (ContinuousMonoidHom.subgroupSubtype _) (subgroupSubtype_quotientMk_smul N) = f :=
  ext fun g ↦ by simp

variable {N} in
/-- Two cocycles of `G ⧸ N` with values in `Aᴺ` are equal when their values, as elements of `A`,
agree at the class of every `g : G`. -/
theorem ext_quotientMk {d d' : Cocycle (G ⧸ N) (FixedPoints.subgroup N A)}
    (h : ∀ g : G, (d g : A) = d' g) : d = d' :=
  ext fun q ↦ by
    induction q using QuotientGroup.induction_on with | H g => exact Subtype.ext (h g)

variable {N} in
/-- The inflation of a cocycle of `G ⧸ N` with values in `Aᴺ` is trivial on `N`. -/
theorem map_quotientMk_apply_of_mem (d : Cocycle (G ⧸ N) (FixedPoints.subgroup N A)) {n : G}
    (hn : n ∈ N) :
    d.map (QuotientTopGroup.mk N) (ContinuousMonoidHom.subgroupSubtype _)
      (subgroupSubtype_quotientMk_smul N) n = 1 := by
  simp [(QuotientGroup.eq_one_iff n).mpr hn]

/-- Descending the inflation of a cocycle of `G ⧸ N` recovers that cocycle. -/
@[simp]
theorem descend_map (d : Cocycle (G ⧸ N) (FixedPoints.subgroup N A))
    (hd : ∀ n ∈ N, d.map (QuotientTopGroup.mk N)
      (ContinuousMonoidHom.subgroupSubtype _) (subgroupSubtype_quotientMk_smul N) n = 1) :
    (d.map (QuotientTopGroup.mk N) (ContinuousMonoidHom.subgroupSubtype _)
      (subgroupSubtype_quotientMk_smul N)).descend N hd = d :=
  ext_quotientMk fun g ↦ by simp

/-- The trivial cocycle descends to the trivial cocycle. -/
@[simp]
theorem descend_one (h : ∀ n ∈ N, (1 : Cocycle G A) n = 1) :
    (1 : Cocycle G A).descend N h = 1 :=
  ext_quotientMk fun g ↦ by simp

/-- **Descent of cocycles**: the cocycles of `G` trivial on `N` correspond to the cocycles of
`G ⧸ N` with values in `Aᴺ`. The forward map is `TauCeti.NonabelianH1.Cocycle.descend`, and the
inverse is inflation, composition with the projection `G → G ⧸ N`. -/
def descendEquiv :
    {f : Cocycle G A // ∀ n ∈ N, f n = 1} ≃ Cocycle (G ⧸ N) (FixedPoints.subgroup N A) where
  toFun f := f.val.descend N f.property
  invFun d := ⟨d.map (QuotientTopGroup.mk N)
    (ContinuousMonoidHom.subgroupSubtype _) (subgroupSubtype_quotientMk_smul N),
    fun _ hn ↦ map_quotientMk_apply_of_mem d hn⟩
  left_inv f := Subtype.ext (map_descend N f.property)
  right_inv d := descend_map N d _

@[simp]
theorem descendEquiv_apply (f : {f : Cocycle G A // ∀ n ∈ N, f n = 1}) :
    descendEquiv N f = f.val.descend N f.property :=
  (rfl)

@[simp]
theorem coe_descendEquiv_symm_apply (d : Cocycle (G ⧸ N) (FixedPoints.subgroup N A)) :
    ((descendEquiv N).symm d : Cocycle G A) =
      d.map (QuotientTopGroup.mk N) (ContinuousMonoidHom.subgroupSubtype _)
        (subgroupSubtype_quotientMk_smul N) :=
  (rfl)

end Cocycle

/-- The class of a cocycle trivial on `N` is the inflation of the class of its descent. -/
theorem infl_mk_descend (f : Cocycle G A) (hf : ∀ n ∈ N, f n = 1) :
    infl N (mk (f.descend N hf)) = mk f := by
  rw [infl_mk, Cocycle.map_descend]

section Surjective

variable {G' A' : Type*} [Group G'] [TopologicalSpace G'] [Group A'] [TopologicalSpace A']
  [MulDistribMulAction G' A'] {ψ : G' →ₜ* G} {φ : A →ₜ* A'}

/-- **Inflation along a surjection is injective.** Let `ψ : G' → G` be surjective and `φ : A → A'`
injective and compatible with `ψ`. If the image of `φ` contains the elements of `A'` fixed by the
kernel of `ψ`, then the induced map `H¹(G, A) → H¹(G', A')` is injective. -/
theorem map_injective_of_surjective (h : ∀ (g : G') (a : A), φ (ψ g • a) = g • φ a)
    (hψ : Function.Surjective ψ) (hφ : Function.Injective φ)
    (hfix : ∀ a' : A', (∀ g, ψ g = 1 → g • a' = a') → a' ∈ Set.range φ) :
    Function.Injective (map ψ φ h) := by
  intro c₁ c₂ hc
  induction c₁ using induction_on with | mk f₁ =>
  induction c₂ using induction_on with | mk f₂ =>
  rw [map_mk, map_mk] at hc
  obtain ⟨a', ha'⟩ := mk_eq_mk_iff.mp hc
  -- The cocycle identity at the elements of the kernel of `ψ` forces `a'` into the image of `φ`.
  obtain ⟨a, rfl⟩ := hfix a' fun g hg ↦ by
    simpa [hg, inv_mul_eq_one, eq_comm (a := a')] using (ha' g).symm
  refine mk_eq_mk_iff.mpr ⟨a, hψ.forall.2 fun g ↦ hφ ?_⟩
  simpa [h] using ha' g

end Surjective

/-- The elements of `A` fixed by the kernel of `G → G ⧸ N` are in the image of `Aᴺ ↪ A`. -/
private theorem mem_range_subgroupSubtype (a : A)
    (ha : ∀ g : G, QuotientTopGroup.mk N g = 1 → g • a = a) :
    a ∈ Set.range (ContinuousMonoidHom.subgroupSubtype (FixedPoints.subgroup N A)) :=
  ⟨⟨a, fun n ↦ ha n (by simp [(QuotientGroup.eq_one_iff (n : G)).2 n.property])⟩, by simp⟩

/-- **Inflation is injective**: for every normal subgroup `N` of `G`, the map
`H¹(G ⧸ N, Aᴺ) → H¹(G, A)` is injective. No continuity of the multiplication of `A` or of the
action of `G` on `A` is needed. -/
theorem infl_injective : Function.Injective (infl (A := A) N) :=
  map_injective_of_surjective (subgroupSubtype_quotientMk_smul N)
    (funext (QuotientTopGroup.mk_apply N) ▸ QuotientGroup.mk_surjective)
    (fun a b h ↦ Subtype.ext <| by simpa using h)
    (mem_range_subgroupSubtype N)

/-- A class is inflated to the base point exactly when it is the base point. -/
@[simp]
theorem infl_eq_one_iff {c : NonabelianH1 (G ⧸ N) (FixedPoints.subgroup N A)} :
    infl N c = 1 ↔ c = 1 :=
  (infl_injective N).eq_iff' (infl_one N)

section Transition

variable {M N P : Subgroup G} [M.Normal] [N.Normal] [P.Normal]

private def transitionCoefficients (h : M ≤ N) :
    FixedPoints.subgroup N A →ₜ* FixedPoints.subgroup M A :=
  ContinuousMonoidHom.subgroupInclusion (fixedPoints_subgroup_antitone G A h)

omit [TopologicalSpace G] [M.Normal] [N.Normal] in
private theorem coe_transitionCoefficients (h : M ≤ N) (a : FixedPoints.subgroup N A) :
    (transitionCoefficients h a : A) = (a : A) :=
  rfl

private theorem transition_smul (h : M ≤ N) (q : G ⧸ M)
    (a : FixedPoints.subgroup N A) :
    transitionCoefficients h (QuotientGroup.mapOfLEContinuousMonoidHom h q • a) =
      q • transitionCoefficients h a := by
  induction q using QuotientGroup.induction_on with | H g =>
  apply Subtype.ext
  simp only [QuotientGroup.mapOfLEContinuousMonoidHom_mk,
    coe_transitionCoefficients, coe_quotient_smul_fixedPoints_subgroup]

namespace Cocycle

/-- Refinement from `G ⧸ N` to `G ⧸ M` for `M ≤ N`, combining quotient pullback and inclusion
of fixed coefficient groups. -/
def transition (h : M ≤ N) (c : Cocycle (G ⧸ N) (FixedPoints.subgroup N A)) :
    Cocycle (G ⧸ M) (FixedPoints.subgroup M A) :=
  c.map (QuotientGroup.mapOfLEContinuousMonoidHom h) (transitionCoefficients h) (transition_smul h)

/-- At a representative `g`, refinement retains the underlying coefficient value. -/
@[simp]
theorem coe_transition_apply (h : M ≤ N)
    (c : Cocycle (G ⧸ N) (FixedPoints.subgroup N A)) (g : G) :
    (transition h c (g : G ⧸ M) : A) = (c (g : G ⧸ N) : A) := by
  simp only [transition, Cocycle.map_apply, QuotientGroup.mapOfLEContinuousMonoidHom_mk,
    coe_transitionCoefficients]

/-- Inflating a refined cocycle agrees with its original inflation. -/
theorem map_transition (h : M ≤ N)
    (c : Cocycle (G ⧸ N) (FixedPoints.subgroup N A)) :
    (transition h c).map (QuotientTopGroup.mk M)
      (ContinuousMonoidHom.subgroupSubtype _) (subgroupSubtype_quotientMk_smul M) =
    c.map (QuotientTopGroup.mk N) (ContinuousMonoidHom.subgroupSubtype _)
      (subgroupSubtype_quotientMk_smul N) := by
  ext g
  simp

/-- Refinement to the same subgroup fixes each cocycle. -/
@[simp]
theorem transition_refl (c : Cocycle (G ⧸ N) (FixedPoints.subgroup N A)) :
    transition (le_refl N) c = c :=
  ext_quotientMk (coe_transition_apply _ c)

/-- Successive refinements agree with direct refinement. -/
theorem transition_transition (hPM : P ≤ M) (hMN : M ≤ N)
    (c : Cocycle (G ⧸ N) (FixedPoints.subgroup N A)) :
    transition hPM (transition hMN c) = transition (hPM.trans hMN) c :=
  ext_quotientMk fun g ↦ by simp

/-- Refinement preserves the trivial cocycle. -/
@[simp]
theorem transition_one (h : M ≤ N) :
    transition h (1 : Cocycle (G ⧸ N) (FixedPoints.subgroup N A)) = 1 :=
  map_one _ _ _

/-- Refinement is injective on cocycles. -/
theorem transition_injective (h : M ≤ N) :
    Function.Injective (transition (A := A) h) := fun c d hcd ↦
  ext_quotientMk fun g ↦ by
    simpa using congrArg (fun f : Cocycle (G ⧸ M) (FixedPoints.subgroup M A) ↦
      (f (g : G ⧸ M) : A)) hcd

end Cocycle

/-- The pointed-set refinement map for `M ≤ N`, induced by quotient pullback and the
inclusion of fixed coefficient groups. -/
def transition (h : M ≤ N) :
    NonabelianH1 (G ⧸ N) (FixedPoints.subgroup N A) →
      NonabelianH1 (G ⧸ M) (FixedPoints.subgroup M A) :=
  map (QuotientGroup.mapOfLEContinuousMonoidHom h) (transitionCoefficients h) (transition_smul h)

/-- Refinement sends a cocycle class to the class of its refinement. -/
@[simp]
theorem transition_mk (h : M ≤ N) (c : Cocycle (G ⧸ N) (FixedPoints.subgroup N A)) :
    transition h (mk c) = mk (c.transition h) :=
  map_mk _ _ _ c

/-- Inflation commutes with refinement. -/
@[simp↓]
theorem infl_transition (h : M ≤ N)
    (a : NonabelianH1 (G ⧸ N) (FixedPoints.subgroup N A)) :
    infl M (transition h a) = infl N a := by
  induction a using induction_on with | mk c =>
  simp only [transition_mk, infl_mk, Cocycle.map_transition]

/-- Refinement to the same subgroup is the identity on cohomology. -/
@[simp]
theorem transition_refl (a : NonabelianH1 (G ⧸ N) (FixedPoints.subgroup N A)) :
    transition (le_refl N) a = a := by
  apply infl_injective N
  exact infl_transition _ a

/-- Successive refinements agree with direct refinement on cohomology. -/
theorem transition_transition (hPM : P ≤ M) (hMN : M ≤ N)
    (a : NonabelianH1 (G ⧸ N) (FixedPoints.subgroup N A)) :
    transition hPM (transition hMN a) = transition (hPM.trans hMN) a := by
  apply infl_injective P
  rw [infl_transition, infl_transition, infl_transition]

/-- Refinement preserves the distinguished cohomology class. -/
@[simp]
theorem transition_one (h : M ≤ N) :
    transition h (1 : NonabelianH1 (G ⧸ N) (FixedPoints.subgroup N A)) = 1 :=
  map_one _ _ _

/-- Each refinement map on nonabelian cohomology is injective. -/
theorem transition_injective (h : M ≤ N) :
    Function.Injective (transition (A := A) h) := by
  intro a b hab
  apply infl_injective N
  simpa only [infl_transition] using congrArg (infl M) hab

/-- A class is refined to the base point exactly when it is the base point. -/
@[simp]
theorem transition_eq_one_iff (h : M ≤ N)
    {a : NonabelianH1 (G ⧸ N) (FixedPoints.subgroup N A)} : transition h a = 1 ↔ a = 1 :=
  (transition_injective h).eq_iff' (transition_one h)

end Transition

/-- For every compatible pair `ψ : G' → G`, `φ : A → A'`, the classes induced from `H¹(G, A)`
restrict to the base point on the kernel of `ψ`. -/
@[simp]
theorem res_ker_map {G' A' : Type*} [Group G'] [TopologicalSpace G'] [Group A']
    [TopologicalSpace A'] [MulDistribMulAction G' A'] {ψ : G' →ₜ* G} {φ : A →ₜ* A'}
    (h : ∀ (g : G') (a : A), φ (ψ g • a) = g • φ a) (c : NonabelianH1 G A) :
    res (ψ : G' →* G).ker (map ψ φ h c) = 1 := by
  induction c using induction_on with | mk f =>
  rw [map_mk, res_mk, mk_eq_one_iff]
  refine ⟨1, fun ⟨n, hn⟩ ↦ ?_⟩
  have hn : ψ n = 1 := MonoidHom.mem_ker.1 hn
  simp [hn]

/-- The restriction to `N` of an inflated class is the base point. -/
@[simp]
theorem res_infl (c : NonabelianH1 (G ⧸ N) (FixedPoints.subgroup N A)) : res N (infl N c) = 1 := by
  have h := res_ker_map (subgroupSubtype_quotientMk_smul N) c
  rwa [QuotientTopGroup.ker_mk] at h

omit [N.Normal] in
/-- **Gauge normalization on a subgroup**: if the class of `f` restricts to the base point of
`H¹(N, A)`, then a twist of `f` is trivial on `N`. The subgroup `N` need not be normal. -/
theorem Cocycle.exists_twist_forall_mem_eq_one [ContinuousMul A] [ContinuousSMul G A]
    {f : Cocycle G A} (h : res N (NonabelianH1.mk f) = 1) : ∃ a : A, ∀ n ∈ N, f.twist a n = 1 := by
  rw [res_mk] at h
  obtain ⟨a, ha⟩ := mk_eq_one_iff.mp h
  refine ⟨a⁻¹, fun n hn ↦ ?_⟩
  have hn := ha ⟨n, hn⟩
  simp only [Cocycle.map_apply, ContinuousMonoidHom.subgroupSubtype_apply,
    ContinuousMonoidHom.id_toFun] at hn
  rw [Cocycle.twist_apply, hn]
  simp [smul_inv']

section QuotientMap

variable {G' A' : Type*} [Group G'] [TopologicalSpace G'] [Group A'] [TopologicalSpace A']
  [MulDistribMulAction G' A'] {ψ : G' →ₜ* G} {φ : A →ₜ* A'}

/-- **Descent of a cocycle along a quotient map.** Let `ψ : G' → G` be a quotient map and
`φ : A → A'` a topological embedding compatible with `ψ`, whose image contains the elements of `A'`
fixed by the kernel of `ψ`. A cocycle of `G'` that is trivial on the kernel of `ψ` is induced by a
cocycle of `G`. The action and the multiplication of `A'` need not be continuous. -/
theorem Cocycle.exists_map_eq (h : ∀ (g : G') (a : A), φ (ψ g • a) = g • φ a)
    (hψ : Topology.IsQuotientMap ψ) (hφ : Topology.IsEmbedding φ)
    (hfix : ∀ a' : A', (∀ g, ψ g = 1 → g • a' = a') → a' ∈ Set.range φ) {f : Cocycle G' A'}
    (hf : ∀ g, ψ g = 1 → f g = 1) : ∃ e : Cocycle G A, e.map ψ φ h = f := by
  replace hf : ∀ n ∈ (ψ : G' →* G).ker, f n = 1 := fun n hn ↦ hf n (MonoidHom.mem_ker.1 hn)
  -- `f` has values in the image of `φ` and is constant on the fibres of `ψ`, so it descends.
  choose d hd using fun g ↦ hfix _ fun n hn ↦
    Cocycle.smul_apply_of_mem hf g (MonoidHom.mem_ker.2 hn)
  have hdc : Continuous d := hφ.continuous_iff.2 <| f.continuous.congr fun g ↦ (hd g).symm
  have hdψ : Function.FactorsThrough d ψ := fun g g' hgg' ↦ hφ.injective <| by
    rw [hd, hd, ← mul_inv_cancel_left g' g]
    exact Cocycle.apply_mul_of_mem hf g' (MonoidHom.mem_ker.2 <| by simp [hgg'])
  obtain ⟨e, he⟩ : ∃ e : C(G, A), ∀ g, e (ψ g) = d g :=
    ⟨hψ.lift (f := ⟨ψ, hψ.continuous⟩) ⟨d, hdc⟩ hdψ,
      DFunLike.congr_fun (hψ.lift_comp (f := ⟨ψ, hψ.continuous⟩) ⟨d, hdc⟩ hdψ)⟩
  replace he (g : G') : φ (e (ψ g)) = f g := by rw [he, hd]
  refine ⟨⟨e, e.continuous, hψ.surjective.forall₂.2 fun g g' ↦ hφ.injective ?_⟩,
    Cocycle.ext fun g ↦ (Cocycle.map_apply ..).trans (he g)⟩
  rw [← _root_.map_mul, he, f.apply_mul, _root_.map_mul, h, he, he]

/-- **Inflation–restriction along a quotient map.** Let `ψ : G' → G` be a quotient map and
`φ : A → A'` a topological embedding compatible with `ψ`, whose image is the group of elements of
`A'` fixed by the kernel of `ψ`. A class in `H¹(G', A')` comes from `H¹(G, A)` exactly when its
restriction to the kernel of `ψ` is the base point. Unlike in `Cocycle.exists_map_eq`, the
multiplication of `A'` and the action of `G'` on `A'` are assumed to be continuous: a class whose
restriction is the base point is trivial on the kernel only after a twist. -/
theorem mem_range_map_iff_res_ker_eq_one [ContinuousMul A'] [ContinuousSMul G' A']
    (h : ∀ (g : G') (a : A), φ (ψ g • a) = g • φ a)
    (hψ : Topology.IsQuotientMap ψ) (hφ : Topology.IsEmbedding φ)
    (hfix : ∀ a' : A', (∀ g, ψ g = 1 → g • a' = a') → a' ∈ Set.range φ) {c : NonabelianH1 G' A'} :
    c ∈ Set.range (map ψ φ h) ↔ res (ψ : G' →* G).ker c = 1 := by
  refine ⟨fun ⟨d, hd⟩ ↦ hd ▸ res_ker_map h d, fun hc ↦ ?_⟩
  induction c using induction_on with | mk f =>
  obtain ⟨a, hf⟩ := Cocycle.exists_twist_forall_mem_eq_one _ hc
  obtain ⟨e, he⟩ := Cocycle.exists_map_eq h hψ hφ hfix fun g hg ↦ hf g (MonoidHom.mem_ker.2 hg)
  exact ⟨mk e, by rw [map_mk, he, mk_twist]⟩

end QuotientMap

/-- **Inflation–restriction**: a class restricts to the base point of `H¹(N, A)` exactly when it is
inflated from `H¹(G ⧸ N, Aᴺ)`. -/
theorem res_eq_one_iff [ContinuousMul A] [ContinuousSMul G A] {c : NonabelianH1 G A} :
    res N c = 1 ↔ c ∈ Set.range (infl N) := by
  have h := mem_range_map_iff_res_ker_eq_one (c := c) (subgroupSubtype_quotientMk_smul N)
    (funext (QuotientTopGroup.mk_apply N) ▸ QuotientGroup.isQuotientMap_mk N)
    (by simpa only [funext (ContinuousMonoidHom.subgroupSubtype_apply _)] using .subtypeVal)
    (mem_range_subgroupSubtype N)
  rw [QuotientTopGroup.ker_mk] at h
  exact h.symm

/-- A class restricting to the base point of `H¹(N, A)` is inflated from exactly one class of
`H¹(G ⧸ N, Aᴺ)`. -/
theorem existsUnique_infl_eq_of_res_eq_one [ContinuousMul A] [ContinuousSMul G A]
    {c : NonabelianH1 G A} (h : res N c = 1) :
    ∃! c' : NonabelianH1 (G ⧸ N) (FixedPoints.subgroup N A), infl N c' = c :=
  let ⟨c', hc'⟩ := (res_eq_one_iff N).mp h
  ⟨c', hc', fun _ hc'' ↦ infl_injective N (hc''.trans hc'.symm)⟩

section NeutralFiber

variable [ContinuousMul A] [ContinuousSMul G A]

/-- **Inflation onto the neutral restriction fibre**: inflation identifies `H¹(G ⧸ N, Aᴺ)` with the
classes of `H¹(G, A)` restricting to the base point of `H¹(N, A)`. Its codomain is this neutral
fibre of restriction, which is in general a proper subset of `H¹(G, A)`. -/
noncomputable def inflNeutralEquiv :
    NonabelianH1 (G ⧸ N) (FixedPoints.subgroup N A) ≃ {c : NonabelianH1 G A // res N c = 1} :=
  Equiv.ofBijective (fun c ↦ ⟨infl N c, res_infl N c⟩)
    ⟨fun _ _ h ↦ infl_injective N (congrArg Subtype.val h), fun c ↦
      let ⟨c', hc'⟩ := (res_eq_one_iff N).mp c.property
      ⟨c', Subtype.ext hc'⟩⟩

@[simp]
theorem coe_inflNeutralEquiv_apply (c : NonabelianH1 (G ⧸ N) (FixedPoints.subgroup N A)) :
    (inflNeutralEquiv N c : NonabelianH1 G A) = infl N c :=
  (rfl)

/-- The inverse of `TauCeti.NonabelianH1.inflNeutralEquiv` sends an inflated class back to its
source. -/
@[simp]
theorem inflNeutralEquiv_symm_apply_infl
    (c : NonabelianH1 (G ⧸ N) (FixedPoints.subgroup N A)) :
    (inflNeutralEquiv N).symm ⟨infl N c, res_infl N c⟩ = c :=
  (inflNeutralEquiv N).symm_apply_apply c

/-- Inflating the inverse image of a class of the neutral restriction fibre recovers that class. -/
@[simp]
theorem infl_inflNeutralEquiv_symm_apply (c : {c : NonabelianH1 G A // res N c = 1}) :
    infl N ((inflNeutralEquiv N).symm c) = c :=
  congrArg Subtype.val ((inflNeutralEquiv N).apply_symm_apply c)

/-- Inflation onto the neutral restriction fibre preserves the base point. -/
@[simp]
theorem inflNeutralEquiv_one :
    inflNeutralEquiv N (1 : NonabelianH1 (G ⧸ N) (FixedPoints.subgroup N A)) = ⟨1, res_one N⟩ :=
  Subtype.ext (infl_one N)

@[simp]
theorem inflNeutralEquiv_symm_one :
    (inflNeutralEquiv N).symm ⟨(1 : NonabelianH1 G A), res_one N⟩ = 1 :=
  (inflNeutralEquiv N).symm_apply_eq.mpr (inflNeutralEquiv_one N).symm

end NeutralFiber

section Compact

variable [IsTopologicalGroup G] [CompactSpace G] {ι : Type*} [Finite ι] {B : ι → Type*}
  [∀ i, Group (B i)] [∀ i, TopologicalSpace (B i)] [∀ i, DiscreteTopology (B i)]
  [∀ i, MulDistribMulAction G (B i)]

/-- **Simultaneous killing**: for `G` compact, finitely many cocycles with discrete coefficients
are all trivial on a single open normal subgroup. The coefficient groups may vary and need not be
finite. -/
theorem Cocycle.exists_openNormalSubgroup_forall_apply_eq_one (f : ∀ i, Cocycle G (B i)) :
    ∃ U : OpenNormalSubgroup G, ∀ i, ∀ n ∈ U, f i n = 1 := by
  obtain ⟨U, hU⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one
    (isClopen_iInter_of_finite fun i ↦ (isClopen_discrete {1}).preimage (f i).continuous)
    (Set.mem_iInter.mpr fun i ↦ by simp)
  exact ⟨U, fun i n hn ↦ Set.mem_iInter.mp (hU hn) i⟩

/-- For `G` compact, finitely many classes with discrete coefficients are all inflated from the
quotient by a single open normal subgroup `U`. Such a quotient is finite
(`Subgroup.quotient_finite_of_isOpen`). -/
theorem exists_forall_mem_range_infl (c : ∀ i, NonabelianH1 G (B i)) :
    ∃ U : OpenNormalSubgroup G, ∀ i, c i ∈ Set.range (infl U.toSubgroup) := by
  choose f hf using fun i ↦ mk_surjective (c i)
  obtain ⟨U, hU⟩ := Cocycle.exists_openNormalSubgroup_forall_apply_eq_one f
  exact ⟨U, fun i ↦ ⟨mk ((f i).descend U.toSubgroup (hU i)), by rw [infl_mk_descend, hf]⟩⟩

end Compact

/-- **Reduction to finite quotients**: for `G` compact and `A` discrete, every class of
`H¹(G, A)` is inflated from `G ⧸ U` for an open normal subgroup `U`. Such a quotient is finite
(`Subgroup.quotient_finite_of_isOpen`). -/
theorem exists_mem_range_infl [IsTopologicalGroup G] [CompactSpace G] [DiscreteTopology A]
    (c : NonabelianH1 G A) : ∃ U : OpenNormalSubgroup G, c ∈ Set.range (infl U.toSubgroup) :=
  let ⟨U, hU⟩ := exists_forall_mem_range_infl fun _ : Unit ↦ c
  ⟨U, hU ()⟩

end NonabelianH1

end TauCeti
