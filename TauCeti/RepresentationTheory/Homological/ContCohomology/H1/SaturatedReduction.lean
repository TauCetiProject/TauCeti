/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Dual.SaturatedSubmodule
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Selmer.Relations
public import TauCeti.RepresentationTheory.Homological.ContCohomology.H1.RelationValue

/-!
# Reductions of saturated modules of classes, cut out by relations

Let a topological monoid `G` act continuously on a topological module `X` over a commutative
ring `O`, and let `L` be an `O`-submodule of `H¹(G, X)`. The continuous cocycles of the classes
of `L` form an `O`-submodule `Z_L` of the maps `G → X`. A *relation* is a finitely supported
`f : G →₀ End_O X`; a map `c : G → X` *obeys* it when `∑_g f(g) (c g) = 0`, and the relation
*holds on* `Z_L` when every member of `Z_L` obeys it. The cocycle rule
`δ_{gh} - δ_g - g δ_h` is such a relation.

If `H¹(G, X) / L` is torsion-free and multiplication by every nonzero divisor of `O` is a
topological embedding of `X`, then `Z_L` is saturated: `r • c ∈ Z_L` with `r` a nonzero divisor
forces `c ∈ Z_L`.

Now let `O` be a discrete valuation ring, `X` finite free over `O`, `Z_L` finitely generated,
and `q : X → N` a surjective equivariant map onto a module `N` with continuous `G`-action, whose
kernel is `a • X` for some `a ≠ 0` and which is compatible with the action of `End_O X` on `N`
(the reduction `X → X / a X`). A relation `f` that holds on `Z_L` vanishes on the coboundaries
with values in `N`, so that its value `λ_f(x) = ∑_g f(g) • z(g)`, for any cocycle `z` of `x`, is
defined on `H¹(G, N)` (`TauCeti.ContCohomology.H1.relationValue`). Then:

* the maps `w : G → N` that obey every relation holding on `Z_L` are the reductions `q ∘ z` of
  the members `z` of `Z_L`; equivalently, they are the continuous cocycles whose classes lie in
  the image `L(N)` of `L` in `H¹(G, N)`;
* `L(N)` is the common kernel of the `λ_f` over the relations `f` that hold on `Z_L`.

## Main definitions

* `TauCeti.ContCohomology.H1.cocyclesOf`: the module `Z_L` of the continuous cocycles of the
  classes of `L`.

## Main results

* `TauCeti.ContCohomology.linearCombination_single_mul_sub_eq_zero_of_mem_Z1`: the cocycle rule
  holds on every continuous cocycle, in particular on `Z_L`.
* `TauCeti.ContCohomology.H1.exists_comp_mem_Z1_mem_map_explicitCoeff1`: for a continuous
  equivariant `q` and `z ∈ Z_L`, `q ∘ z` is a continuous cocycle whose class lies in `L(N)`.
* `TauCeti.ContCohomology.H1.exists_mem_cocyclesOf_comp_eq_iff_mem_map_explicitCoeff1`: for a
  surjective `q`, the reductions `q ∘ z` of the members of `Z_L` are the continuous cocycles whose
  classes lie in `L(N)`.
* `TauCeti.ContCohomology.H1.relationValue_eq_zero_of_mem_iSup_map_explicitCoeff1`: for
  continuous equivariant `q_i : X → N` compatible with the action of `End_O X`, the value `λ_f`
  of a relation that holds on `Z_L` and vanishes on the coboundaries of `N` vanishes on the
  supremum of the images of `L` under the coefficient maps of the `q_i`.
* `TauCeti.ContCohomology.H1.isClosed_saturation_cocyclesOf`: `Z_L` is saturated when `H¹ / L`
  is torsion-free and the nonzero divisors of `O` act on `X` by embeddings.
* `TauCeti.ContCohomology.H1.linearCombination_comp_eq_zero_of_mem_cocyclesOf`: for `q`
  compatible with the coefficients, `q ∘ c` obeys every relation that holds on `Z_L`, `c ∈ Z_L`.
* `TauCeti.ContCohomology.H1.linearCombination_d0_eq_zero`: a relation that holds on `Z_L`
  vanishes on the coboundaries with values in `N`; the case of one surjective map of
  `TauCeti.ContCohomology.H1.linearCombination_d0_eq_zero_of_forall_exists_mem_range`, for maps
  `q_i : X → N` whose ranges cover `N`.
* `TauCeti.ContCohomology.H1.exists_mem_cocyclesOf_comp_eq_iff`: a map `w : G → N` obeys every
  relation that holds on `Z_L` if and only if `w = q ∘ z` for some `z ∈ Z_L`.
* `TauCeti.ContCohomology.H1.forall_linearCombination_cocyclesOf_iff_mem_map_explicitCoeff1`: a
  map `w : G → N` obeys every relation that holds on `Z_L` if and only if it is a continuous
  cocycle whose class lies in `L(N)`.
* `TauCeti.ContCohomology.H1.mem_map_explicitCoeff1_iff_forall_relationValue_eq_zero`: `L(N)` is
  the common kernel of the values `λ_f` of the relations `f` that hold on `Z_L`.

## References

* S. Bloch and K. Kato, *L-functions and Tamagawa numbers of motives*, The Grothendieck
  Festschrift, Vol. I, Progress in Mathematics 86, Birkhäuser, 1990: the source of the finite
  local condition `H¹_f`, a saturated module of classes of this kind.
* The folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207: the formal proof whose route these results follow.
-/

public section

open Submodule Pointwise

namespace TauCeti.ContCohomology

section Cocycles

variable {G : Type*} [Monoid G] [TopologicalSpace G] {O X : Type*} [Semiring O] [AddCommGroup X]
  [Module O X] [TopologicalSpace X] [IsTopologicalAddGroup X] [DistribMulAction G X]
  [ContinuousSMul G X] [SMulCommClass G O X] [ContinuousConstSMul O X]

/-- **The cocycles of a module of classes.** For an `O`-submodule `L` of `H¹(G, X)`, the
`O`-submodule `Z_L` of the maps `G → X` that are continuous cocycles whose classes lie in `L`. -/
def H1.cocyclesOf (L : Submodule O (H1 G X)) : Submodule O (G → X) where
  carrier := {c | ∃ hc : c ∈ Z1 G X, ((⟨c, hc⟩ : Z1 G X) : H1 G X) ∈ L}
  add_mem' := fun ⟨hc, hL⟩ ⟨hc', hL'⟩ ↦ ⟨add_mem hc hc', L.add_mem hL hL'⟩
  zero_mem' := ⟨zero_mem _, L.zero_mem⟩
  smul_mem' r _ := fun ⟨hc, hL⟩ ↦
    ⟨smul_mem_Z1 r hc, by simpa only [H1.smul_mk] using L.smul_mem r hL⟩

variable {L L' : Submodule O (H1 G X)}

/-- A map lies in `Z_L` exactly when it is a continuous cocycle whose class lies in `L`. -/
theorem H1.mem_cocyclesOf_iff {c : G → X} :
    c ∈ H1.cocyclesOf L ↔ ∃ hc : c ∈ Z1 G X, ((⟨c, hc⟩ : Z1 G X) : H1 G X) ∈ L :=
  Iff.rfl

/-- A continuous cocycle lies in `Z_L` exactly when its class lies in `L`. -/
@[simp]
theorem H1.coe_mem_cocyclesOf_iff (z : Z1 G X) :
    (z : G → X) ∈ H1.cocyclesOf L ↔ (z : H1 G X) ∈ L :=
  H1.mem_cocyclesOf_iff.trans ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨z.property, h⟩⟩

/-- `Z_L` grows with `L`. -/
theorem H1.cocyclesOf_mono (h : L ≤ L') : H1.cocyclesOf L ≤ H1.cocyclesOf L' := fun _ hc ↦
  have ⟨hc, hL⟩ := H1.mem_cocyclesOf_iff.1 hc
  H1.mem_cocyclesOf_iff.2 ⟨hc, h hL⟩

/-- The cocycles of all classes are the continuous cocycles. -/
@[simp]
theorem H1.mem_cocyclesOf_top {c : G → X} :
    c ∈ H1.cocyclesOf (⊤ : Submodule O (H1 G X)) ↔ c ∈ Z1 G X :=
  H1.mem_cocyclesOf_iff.trans ⟨fun ⟨hc, _⟩ ↦ hc, fun hc ↦ ⟨hc, mem_top⟩⟩

/-- The cocycles of the class `0` are the coboundaries. -/
@[simp]
theorem H1.mem_cocyclesOf_bot {c : G → X} :
    c ∈ H1.cocyclesOf (⊥ : Submodule O (H1 G X)) ↔ c ∈ B1 G X :=
  H1.mem_cocyclesOf_iff.trans ⟨fun ⟨_, h⟩ ↦ H1pi_eq_zero_iff.1 ((mem_bot O).1 h),
    fun hc ↦ ⟨B1_le_Z1 G X hc, (mem_bot O).2 (H1pi_eq_zero_iff.2 hc)⟩⟩

/-- The coboundaries lie in `Z_L`: their class is `0`. -/
theorem H1.d0_mem_cocyclesOf (L : Submodule O (H1 G X)) (m : X) :
    d0 G X m ∈ H1.cocyclesOf L := by
  refine H1.mem_cocyclesOf_iff.2 ⟨B1_le_Z1 G X (d0_mem_B1 m), ?_⟩
  rw [(H1pi_eq_zero_iff (f := ⟨d0 G X m, _⟩)).2 (d0_mem_B1 m)]
  exact L.zero_mem

omit [ContinuousSMul G X] [ContinuousConstSMul O X] in
/-- **The cocycle rule holds on continuous cocycles.** Every continuous cocycle `c`, in
particular every member of `Z_L`, obeys the relation `δ_{gh} - δ_g - g δ_h`, that is
`c (g * h) - c g - g • c h = 0`. -/
theorem linearCombination_single_mul_sub_eq_zero_of_mem_Z1 {c : G → X} (hc : c ∈ Z1 G X)
    (g h : G) :
    Finsupp.linearCombination (Module.End O X) c (Finsupp.single (g * h) 1 -
      Finsupp.single g 1 - Finsupp.single h (DistribSMul.toLinearMap O X g)) = 0 :=
  linearCombination_single_mul_sub_eq_zero_of_apply_mul
    (fun g h ↦ ((mem_Z1_iff.1 hc).2 g h).trans (add_comm _ _)) g h

/-- **Reductions of members of `Z_L` obey the relations that hold on `Z_L`.** Let `q : X → N` be
an additive map compatible with actions of a semiring `A` on `X` and `N`. If a relation
`f : G →₀ A` holds on `Z_L`, then `q ∘ c` obeys it for every `c ∈ Z_L`. -/
theorem H1.linearCombination_comp_eq_zero_of_mem_cocyclesOf {N A : Type*} [AddCommGroup N]
    [Semiring A] [Module A X] [Module A N] (q : X →+ N)
    (hqA : ∀ (e : A) (x : X), q (e • x) = e • q x) {f : G →₀ A}
    (hf : ∀ c ∈ H1.cocyclesOf L, Finsupp.linearCombination A c f = 0) {c : G → X}
    (hc : c ∈ H1.cocyclesOf L) : Finsupp.linearCombination A (⇑q ∘ c) f = 0 := by
  -- `q` is `A`-linear, so it commutes with linear combinations
  have h := (Finsupp.apply_linearCombination A
    { toFun := q, map_add' := map_add q, map_smul' := hqA } c f).symm
  rwa [hf c hc, map_zero] at h

/-- **Relations holding on `Z_L` vanish on the coboundaries of `N`, for a family of maps.** Let
`q_i : X → N` be equivariant additive maps, compatible with actions of a semiring `A` on `X` and
`N`, whose ranges cover `N`. A relation `f : G →₀ A` that holds on `Z_L` vanishes on every
coboundary `g ↦ g • n - n` of `N`. -/
theorem H1.linearCombination_d0_eq_zero_of_forall_exists_mem_range {N A ι : Type*}
    [AddCommGroup N] [DistribMulAction G N] [Semiring A] [Module A X] [Module A N]
    (q : ι → X →+[G] N) (hqA : ∀ i (e : A) (x : X), q i (e • x) = e • q i x)
    (hN : ∀ n, ∃ i, n ∈ Set.range (q i)) {f : G →₀ A}
    (hf : ∀ c ∈ H1.cocyclesOf L, Finsupp.linearCombination A c f = 0) (n : N) :
    Finsupp.linearCombination A (d0 G N n) f = 0 := by
  obtain ⟨i, m, rfl⟩ := hN n
  have hd : d0 G N (q i m) = q i ∘ d0 G X m :=
    funext fun g ↦ (map_d0_apply (q i : X →+ N) (q i).map_smul m g).symm
  rw [hd]
  exact H1.linearCombination_comp_eq_zero_of_mem_cocyclesOf (q i : X →+ N) (hqA i) hf
    (H1.d0_mem_cocyclesOf L m)

/-- **Relations holding on `Z_L` vanish on the coboundaries of `N`.** Let `q : X → N` be a
surjective equivariant additive map, compatible with actions of a semiring `A` on `X` and `N`.
A relation `f : G →₀ A` that holds on `Z_L` vanishes on every coboundary `g ↦ g • n - n` of
`N`. -/
theorem H1.linearCombination_d0_eq_zero {N A : Type*} [AddCommGroup N] [DistribMulAction G N]
    [Semiring A] [Module A X] [Module A N] (q : X →+[G] N) (hq : Function.Surjective q)
    (hqA : ∀ (e : A) (x : X), q (e • x) = e • q x) {f : G →₀ A}
    (hf : ∀ c ∈ H1.cocyclesOf L, Finsupp.linearCombination A c f = 0) (n : N) :
    Finsupp.linearCombination A (d0 G N n) f = 0 :=
  H1.linearCombination_d0_eq_zero_of_forall_exists_mem_range (fun _ : Unit ↦ q) (fun _ ↦ hqA)
    (fun n ↦ ⟨(), hq n⟩) hf n

end Cocycles

section Lifting

variable {G : Type*} [Monoid G] [TopologicalSpace G] {O X : Type*} [Ring O] [AddCommGroup X]
  [Module O X] [TopologicalSpace X] [IsTopologicalAddGroup X] [DistribMulAction G X]
  [ContinuousSMul G X] [SMulCommClass G O X] [ContinuousConstSMul O X]
  {L : Submodule O (H1 G X)} {N : Type*} [AddCommGroup N] [TopologicalSpace N]
  [IsTopologicalAddGroup N] [DistribMulAction G N] [ContinuousSMul G N]

/-- **Reductions of members of `Z_L` are cocycles of classes of the image of `L`.** For a
continuous equivariant `q : X → N` and `z ∈ Z_L`, the map `q ∘ z` is a continuous cocycle whose
class lies in the image `L(N)` of `L` under the coefficient map of `q`. -/
theorem H1.exists_comp_mem_Z1_mem_map_explicitCoeff1 (q : X →+[G] N) (hqc : Continuous q)
    {z : G → X} (hz : z ∈ H1.cocyclesOf L) :
    ∃ hw : ⇑q ∘ z ∈ Z1 G N, ((⟨⇑q ∘ z, hw⟩ : Z1 G N) : H1 G N) ∈
      L.toAddSubgroup.map (explicitCoeff1 G X q hqc) := by
  obtain ⟨hz, hzL⟩ := H1.mem_cocyclesOf_iff.1 hz
  have hc : _ = ⇑q ∘ z :=
    coe_cocyclesMap1_id_eq_comp G X N (q : X →+ N) hqc (fun g m ↦ map_smul q g m) ⟨z, hz⟩
  refine ⟨by rw [← hc]; exact Subtype.property _, AddSubgroup.mem_map.2 ⟨_, hzL, ?_⟩⟩
  rw [explicitCoeff1_mk]
  exact congrArg _ (Subtype.ext hc)

/-- **The reductions of `Z_L` are the cocycles of the image of `L`.** For a surjective,
continuous, equivariant `q : X → N`, a map `w : G → N` is `q ∘ z` for some `z ∈ Z_L` if and
only if it is a continuous cocycle whose class lies in the image `L(N)` of `L` under the
coefficient map of `q`. -/
theorem H1.exists_mem_cocyclesOf_comp_eq_iff_mem_map_explicitCoeff1 (q : X →+[G] N)
    (hqc : Continuous q) (hq : Function.Surjective q) (w : G → N) :
    (∃ z ∈ H1.cocyclesOf L, ⇑q ∘ z = w) ↔
      ∃ hw : w ∈ Z1 G N, ((⟨w, hw⟩ : Z1 G N) : H1 G N) ∈
        L.toAddSubgroup.map (explicitCoeff1 G X q hqc) := by
  refine ⟨fun ⟨z, hzZ, hzw⟩ ↦ hzw ▸ H1.exists_comp_mem_Z1_mem_map_explicitCoeff1 q hqc hzZ, ?_⟩
  simp only [AddSubgroup.mem_map, Submodule.mem_toAddSubgroup]
  · rintro ⟨hw, y, hyL, hy⟩
    induction y using QuotientAddGroup.induction_on with
    | H z =>
      rw [explicitCoeff1_mk, H1pi_eq_iff] at hy
      obtain ⟨n, hn⟩ := mem_B1_iff.1 hy
      obtain ⟨m, rfl⟩ := hq n
      refine ⟨z - d0 G X m, sub_mem ((H1.coe_mem_cocyclesOf_iff z).2 hyL)
        (H1.d0_mem_cocyclesOf L m), funext fun g ↦ ?_⟩
      -- the value at `g` of the coboundary `q ∘ z - w` of `q m`
      have hc : _ = ⇑q ∘ (z : G → X) :=
        coe_cocyclesMap1_id_eq_comp G X N (q : X →+ N) hqc (fun g m ↦ map_smul q g m) z
      have hg : g • q m - q m = q ((z : G → X) g) - w g :=
        (hn g).trans (congrArg (· - w g) (congrFun hc g))
      simp [d0_apply, hg]

end Lifting

section Values

variable {G : Type*} [Monoid G] [TopologicalSpace G] {O X : Type*} [Ring O] [AddCommGroup X]
  [Module O X] [TopologicalSpace X] [IsTopologicalAddGroup X] [DistribMulAction G X]
  [ContinuousSMul G X] [SMulCommClass G O X] [ContinuousConstSMul O X]
  {L : Submodule O (H1 G X)} {N : Type*} [AddCommGroup N] [TopologicalSpace N]
  [IsTopologicalAddGroup N] [DistribMulAction G N] [ContinuousSMul G N] {ι : Type*}
  (q : ι → X →+[G] N) (hqc : ∀ i, Continuous (q i)) [Module (Module.End O X) N]
  (hqA : ∀ i (e : Module.End O X) (x : X), q i (e • x) = e • q i x)

include hqA in
/-- **The values of the relations vanish on the images of `L`.** Let `q_i : X → N` be continuous
equivariant additive maps compatible with the action of `End_O X`, and `f` a relation that holds
on `Z_L` and vanishes on the coboundaries with values in `N` (`hd`). Then its value `λ_f`
vanishes on the supremum of the images of `L` under the coefficient maps of the `q_i`. -/
theorem H1.relationValue_eq_zero_of_mem_iSup_map_explicitCoeff1 {f : G →₀ Module.End O X}
    (hf : ∀ c ∈ H1.cocyclesOf L, Finsupp.linearCombination (Module.End O X) c f = 0)
    (hd : ∀ n : N, Finsupp.linearCombination (Module.End O X) (d0 G N n) f = 0)
    {x : H1 G N} (hx : x ∈ ⨆ i, L.toAddSubgroup.map (explicitCoeff1 G X (q i) (hqc i))) :
    H1.relationValue (R := ℕ) f hd x = 0 := by
  -- each image of `L` lies in the kernel of `λ_f`
  refine (iSup_le (fun i ↦ ?_) : _ ≤ (H1.relationValue (R := ℕ) f hd).toAddMonoidHom.ker) hx
  rintro _ ⟨y, hyL, rfl⟩
  rw [AddMonoidHom.mem_ker, LinearMap.toAddMonoidHom_coe]
  induction y using QuotientAddGroup.induction_on with
  | H z =>
    have hc : _ = ⇑(q i) ∘ (z : G → X) := coe_cocyclesMap1_id_eq_comp G X N (q i : X →+ N)
      (hqc i) (fun g m ↦ map_smul (q i) g m) z
    rw [explicitCoeff1_mk, H1.relationValue_mk, hc]
    exact H1.linearCombination_comp_eq_zero_of_mem_cocyclesOf (q i : X →+ N) (hqA i) hf
      ((H1.coe_mem_cocyclesOf_iff z).2 hyL)

end Values

section Reduction

variable {G : Type*} [Monoid G] [TopologicalSpace G] {O X : Type*} [CommRing O] [AddCommGroup X]
  [Module O X] [TopologicalSpace X] [IsTopologicalAddGroup X] [DistribMulAction G X]
  [ContinuousSMul G X] [SMulCommClass G O X] [ContinuousConstSMul O X]
  {L : Submodule O (H1 G X)} {N : Type*} [AddCommGroup N]

/-- **`Z_L` is saturated.** If `H¹(G, X) / L` is torsion-free and every nonzero divisor `r` of
`O` acts on `X` by a topological embedding, then `r • c ∈ Z_L` forces `c ∈ Z_L`. -/
theorem H1.isClosed_saturation_cocyclesOf
    (hX : ∀ r ∈ nonZeroDivisors O, Topology.IsEmbedding fun x : X ↦ r • x)
    [Module.IsTorsionFree O (H1 G X ⧸ L)] :
    (saturation (nonZeroDivisors O)).IsClosed (H1.cocyclesOf L) := by
  rw [isClosed_saturation_iff]
  intro r hr c hrcL
  obtain ⟨hrc, hrL⟩ := H1.mem_cocyclesOf_iff.1 hrcL
  obtain ⟨hcont, hcoc⟩ := mem_Z1_iff.1 hrc
  have hc : c ∈ Z1 G X := mem_Z1_iff.2 ⟨(hX r hr).continuous_iff.2 hcont,
    fun g h ↦ (hX r hr).injective (by simpa [smul_add, smul_comm g r] using hcoc g h)⟩
  refine H1.mem_cocyclesOf_iff.2 ⟨hc, isTorsionFree_quotient_iff.1 inferInstance r
    ((⟨c, hc⟩ : Z1 G X) : H1 G X) (isRegular_iff_mem_nonZeroDivisors.2 hr) ?_⟩
  rwa [H1.smul_mk]

variable [IsDomain O] [IsDiscreteValuationRing O] [Module.Free O X] [Module.Finite O X]
  (hX : ∀ r ∈ nonZeroDivisors O, Topology.IsEmbedding fun x : X ↦ r • x)
  [Module.IsTorsionFree O (H1 G X ⧸ L)] (hfg : (H1.cocyclesOf L).FG)
  [Module (Module.End O X) N] {a : O} (ha : a ≠ 0)

include hX hfg ha in
/-- **The maps obeying the relations are the reductions of `Z_L`.** Let `O` be a discrete
valuation ring, `X` finite free with every nonzero divisor of `O` acting by an embedding,
`H¹(G, X) / L` torsion-free and `Z_L` finitely generated. Let `q : X → N` be surjective, with
kernel `a • X` for some `a ≠ 0` and `q (e x) = e • q x` for `e : End_O X`. A map `w : G → N`
obeys every relation that holds on `Z_L` if and only if `w = q ∘ z` for some `z ∈ Z_L`. -/
theorem H1.exists_mem_cocyclesOf_comp_eq_iff (q : X →+ N) (hq : Function.Surjective q)
    (hqA : ∀ (e : Module.End O X) (x : X), q (e • x) = e • q x)
    (hker : ∀ x, q x = 0 ↔ x ∈ a • (⊤ : Submodule O X)) (w : G → N) :
    (∃ z ∈ H1.cocyclesOf L, ⇑q ∘ z = w) ↔ ∀ f : G →₀ Module.End O X,
      (∀ c ∈ H1.cocyclesOf L, Finsupp.linearCombination (Module.End O X) c f = 0) →
        Finsupp.linearCombination (Module.End O X) w f = 0 := by
  -- `q` is `End_O X`-linear, so it commutes with linear combinations
  have hcomp (c : G → X) (f : G →₀ Module.End O X) :
      Finsupp.linearCombination (Module.End O X) (q ∘ c) f =
        q (Finsupp.linearCombination (Module.End O X) c f) :=
    (Finsupp.apply_linearCombination _
      { toFun := q, map_add' := map_add q, map_smul' := hqA } c f).symm
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨z, hz, rfl⟩ f hf
    rw [hcomp, hf z hz, map_zero]
  · choose y hy using fun g ↦ hq (w g)
    have hyq : ⇑q ∘ y = w := funext hy
    obtain ⟨z, hz, u, hu, rfl⟩ := mem_sup.1 <|
      (mem_sup_smul_top_iff_forall_linearCombination_mem hfg
        (H1.isClosed_saturation_cocyclesOf hX) ha).2
        fun f hf ↦ (hker _).1 (by rw [← hcomp, hyq]; exact h f hf)
    obtain ⟨v, rfl⟩ := mem_smul_top_iff_exists.1 hu
    refine ⟨z, hz, funext fun g ↦ ?_⟩
    simp [← hyq, (hker _).2 (mem_smul_top_iff_exists.2 ⟨v g, rfl⟩)]

variable [TopologicalSpace N] [IsTopologicalAddGroup N] [DistribMulAction G N]
  [ContinuousSMul G N] (q : X →+[G] N) (hqc : Continuous q) (hq : Function.Surjective q)
  (hqA : ∀ (e : Module.End O X) (x : X), q (e • x) = e • q x)
  (hker : ∀ x, q x = 0 ↔ x ∈ a • (⊤ : Submodule O X))

include hX hfg ha hq hqA hker in
/-- **The maps obeying the relations are the cocycles of the classes of `L(N)`.** Under the
hypotheses of `TauCeti.ContCohomology.H1.exists_mem_cocyclesOf_comp_eq_iff`, with `q`
equivariant and continuous and `N` carrying a continuous action of `G`, a map `w : G → N` obeys
every relation that holds on `Z_L` if and only if it is a continuous cocycle whose class lies in
the image `L(N)` of `L` in `H¹(G, N)`. -/
theorem H1.forall_linearCombination_cocyclesOf_iff_mem_map_explicitCoeff1 (w : G → N) :
    (∀ f : G →₀ Module.End O X,
      (∀ c ∈ H1.cocyclesOf L, Finsupp.linearCombination (Module.End O X) c f = 0) →
        Finsupp.linearCombination (Module.End O X) w f = 0) ↔
      ∃ hw : w ∈ Z1 G N, ((⟨w, hw⟩ : Z1 G N) : H1 G N) ∈
        L.toAddSubgroup.map (explicitCoeff1 G X q hqc) := by
  rw [← H1.exists_mem_cocyclesOf_comp_eq_iff hX hfg ha (q : X →+ N) hq hqA hker]
  simp only [AddMonoidHom.coe_ofClass]
  exact H1.exists_mem_cocyclesOf_comp_eq_iff_mem_map_explicitCoeff1 q hqc hq w

include hX hfg ha hq hqA hker in
/-- **The image of `L` is the common kernel of the relation values.** Under the hypotheses of
`TauCeti.ContCohomology.H1.forall_linearCombination_cocyclesOf_iff_mem_map_explicitCoeff1`, a
class `x ∈ H¹(G, N)` lies in the image `L(N)` of `L` if and only if `λ_f(x) = 0` for every
relation `f` that holds on `Z_L`, where `λ_f(x) = ∑_g f(g) • z(g)` for any cocycle `z` of `x`
(`TauCeti.ContCohomology.H1.relationValue`, made well defined by
`TauCeti.ContCohomology.H1.linearCombination_d0_eq_zero`). -/
theorem H1.mem_map_explicitCoeff1_iff_forall_relationValue_eq_zero (x : H1 G N) :
    x ∈ L.toAddSubgroup.map (explicitCoeff1 G X q hqc) ↔ ∀ f : G →₀ Module.End O X,
      ∀ hf : ∀ c ∈ H1.cocyclesOf L, Finsupp.linearCombination (Module.End O X) c f = 0,
        H1.relationValue (R := ℕ) f (H1.linearCombination_d0_eq_zero q hq hqA hf) x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | H w =>
    simp only [H1.relationValue_mk]
    rw [H1.forall_linearCombination_cocyclesOf_iff_mem_map_explicitCoeff1 hX hfg ha q hqc hq hqA
      hker]
    exact ⟨fun h ↦ ⟨w.property, h⟩, fun ⟨_, h⟩ ↦ h⟩

end Reduction

end TauCeti.ContCohomology
