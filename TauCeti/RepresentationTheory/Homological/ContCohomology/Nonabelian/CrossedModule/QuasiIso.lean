/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.CrossedModule.Functoriality
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.CrossedModule.HNegOne
public import TauCeti.Topology.Discrete

/-!
# Quasi-isomorphism invariance of the cohomology of a crossed module

Let a topological group `G` act compatibly on crossed modules `M : T → H` and `M' : T' → H'` with
discrete sources, and let `f : M.Hom M'` be a `G`-equivariant morphism of crossed modules. Viewing
a crossed module as a two-term complex, `f` is a **quasi-isomorphism** when it induces
isomorphisms `ker ∂ ≅ ker ∂'` and `coker ∂ ≅ coker ∂'` (`TauCeti.CrossedModule.Hom.kerMap`,
`TauCeti.CrossedModule.Hom.cokerMap`). A quasi-isomorphism induces bijections

`H⁻¹(G, T → H) ≃ H⁻¹(G, T' → H')`, `H⁰(G, T → H) ≃ H⁰(G, T' → H')` and
`H¹(G, T → H) ≃ H¹(G, T' → H')`,

the first always, the second when `H` is discrete and `G` acts continuously on it, and the third
when `H` and `H'` are discrete and `G` acts continuously on both.

The bijection on `H⁻¹` is `TauCeti.CrossedModule.hNegOneMap_bijective`. In degrees `0` and `1` the
argument works on cocycles. Since `f` is injective on `ker ∂`, an element `t` of `T` is determined
by the pair `(∂ t, f.left t)` (`TauCeti.CrossedModule.Hom.kerMap_injective_iff`), and since `f`
is surjective on `ker ∂` and injective on `coker ∂`, every compatible pair `(h, t')` with
`∂' t' = f.right h` arises from some `t`
(`TauCeti.CrossedModule.Hom.exists_boundary_eq_and_left_eq`). So a cocycle of `M'` whose
component in `H'` comes from `H` lifts to a cocycle of `M`, the lift being continuous because it
is determined by continuous data; surjectivity of `f` on `coker ∂` moves every cocycle of `M'`,
within its class, into this form.

The lift of a `0`-cocycle `(f.right h, u')` is a `0`-cocycle `(h, v)` with
`∂ (v g) = h⁻¹ * g • h`, and `v` is continuous only if the orbit map `g ↦ g • h` is locally
constant. So the degree-zero surjectivity takes `H` discrete with a continuous action of `G`, and
the degree-one statement takes both `H` and `H'` discrete with continuous actions of `G`, as in
Galois cohomology. This hypothesis cannot be dropped: let `G` be
a profinite group with a discontinuous homomorphism `χ : G → ℤ/2` (such as `G = (ℤ/2)^ℕ`), acting
on `H = (ℤ/2)²` by swapping the coordinates through `χ`, let `T = ℤ/2` map to the diagonal of `H`,
and let `f` be the morphism to `1 → ℤ/2` given by the sum of the coordinates. Then `f` is a
quasi-isomorphism and `H⁰(G, 1 → ℤ/2) = ℤ/2`, but `H⁰(G, T → H)` is trivial: the elements `(1, 0)`
and `(0, 1)` of `H` are not the element of any `0`-cocycle, since the only candidate for its map
`G → T` is `χ`, which is not continuous.

## Main results

* `TauCeti.CrossedModule.H0.map_injective`, `TauCeti.CrossedModule.H0.map_surjective`,
  `TauCeti.CrossedModule.H0.map_bijective`: a quasi-isomorphism induces a bijection on `H⁰` when
  `H` is discrete and `G` acts continuously on it, with injectivity needing no condition on `H`
  and only that `f` is bijective on `ker ∂` and injective on `coker ∂`.
* `TauCeti.CrossedModule.H1.map_bijective`: a quasi-isomorphism of crossed modules of discrete
  groups with a continuous action of `G` induces a bijection on `H¹`.

## References

* J.-P. Labesse, *Cohomologie, stabilisation et changement de base*, Astérisque 257 (1999),
  §1.2, Proposition 1.2.2.
* M. Kisin, *Mod p points on Shimura varieties of abelian type*, J. Amer. Math. Soc. 30 (2017),
  §3.2.7 (2).
-/

public section

namespace TauCeti

open NonabelianH1

namespace CrossedModule

variable {G T H T' H' : Type*} [Group G] [TopologicalSpace G] [Group T] [TopologicalSpace T]
  [DiscreteTopology T] [Group H] [MulDistribMulAction G T] [MulDistribMulAction G H]
  [ContinuousSMul G T] [Group T'] [TopologicalSpace T'] [DiscreteTopology T'] [Group H']
  [MulDistribMulAction G T'] [MulDistribMulAction G H'] [ContinuousSMul G T']
  {M : CrossedModule T H} {M' : CrossedModule T' H'} [M.IsEquivariant G] [M'.IsEquivariant G]
  (f : M.Hom M') (hl : ∀ (g : G) (t : T), f.left (ContinuousMonoidHom.id G g • t) = g • f.left t)
  (hr : ∀ (g : G) (h : H), f.right (ContinuousMonoidHom.id G g • h) = g • f.right h)

omit [DiscreteTopology T] in
/-- **Continuous lifts along a quasi-isomorphism**: if `f` is bijective on the kernels and injective
on the cokernels of the boundaries and `H` is discrete, a continuous pair `b : X → H`,
`c : X → T'` with `∂' ∘ c = f.right ∘ b` is `(∂ ∘ v, f.left ∘ v)` for a continuous `v : X → T`. -/
private theorem exists_continuous_lift {X : Type*} [TopologicalSpace X] [TopologicalSpace H]
    [DiscreteTopology H] (hk : Function.Bijective f.kerMap) (hc : Function.Injective f.cokerMap)
    {b : X → H} {c : X → T'} (hb : Continuous b) (hcc : Continuous c)
    (hbc : ∀ x, M'.boundary (c x) = f.right (b x)) :
    ∃ v : X → T, Continuous v ∧ ∀ x, M.boundary (v x) = b x ∧ f.left (v x) = c x := by
  choose v hv using fun x ↦ f.exists_boundary_eq_and_left_eq hk.2 hc (hbc x)
  refine ⟨v, continuous_of_injective_comp (f.kerMap_injective_iff.mp hk.1) ?_, hv⟩
  simp only [MonoidHom.prod_apply, hv]
  exact hb.prodMk hcc

namespace H0

/-- A `G`-equivariant morphism of crossed modules that is bijective on the kernels of the
boundaries and injective on their cokernels induces an injective map on `H⁰`. -/
theorem map_injective (hk : Function.Bijective f.kerMap) (hc : Function.Injective f.cokerMap) :
    Function.Injective (map (ContinuousMonoidHom.id G) f hl hr) := by
  refine (injective_iff_map_eq_one _).mpr fun x hx ↦ ?_
  induction x using induction_on with | mk z =>
  obtain ⟨t', he, hu⟩ := mk_eq_one_iff.mp ((map_mk _ f hl hr z).symm.trans hx)
  rw [ZeroCocycle.map_elem] at he
  obtain ⟨t, ht, hft⟩ := f.exists_boundary_eq_and_left_eq hk.2 hc he.symm
  refine mk_eq_one_iff.mpr ⟨t, ht.symm, Cocycle.ext fun g ↦ ?_⟩
  refine (f.kerMap_injective_iff.mp hk.1) (Prod.ext ?_ ?_)
  · simp [z.boundary_cocycle, ← ht]
  · have hl' (g : G) (t : T) : f.left (g • t) = g • f.left t := by simpa using hl g t
    simpa [hl', hft] using DFunLike.congr_fun hu g

section Surjective

variable [TopologicalSpace H] [DiscreteTopology H] [ContinuousSMul G H]

omit [ContinuousSMul G T] [ContinuousSMul G T'] in
/-- A `0`-cocycle of `M'` whose element of `H'` is the image of `h : H` lifts to a `0`-cocycle of
`M` with element `h`. -/
private theorem exists_zeroCocycle_map_eq (hk : Function.Bijective f.kerMap)
    (hc : Function.Injective f.cokerMap) (z' : ZeroCocycle G M') {h : H}
    (hh : z'.elem = f.right h) :
    ∃ z : ZeroCocycle G M, ZeroCocycle.map (ContinuousMonoidHom.id G) f hl hr z = z' := by
  have hl' (g : G) (t : T) : f.left (g • t) = g • f.left t := by simpa using hl g t
  have hr' (g : G) (h : H) : f.right (g • h) = g • f.right h := by simpa using hr g h
  obtain ⟨v, hvc, hv⟩ := exists_continuous_lift f hk hc (b := fun g : G ↦ h⁻¹ * g • h)
    (continuous_const.mul (continuous_id.smul continuous_const)) z'.cocycle.continuous
    fun g ↦ by rw [z'.boundary_cocycle, hh]; simp [hr']
  refine ⟨⟨h, ⟨v, hvc, fun g k ↦ (f.kerMap_injective_iff.mp hk.1) (Prod.ext ?_ ?_)⟩,
    fun g ↦ (hv g).1⟩, ?_⟩
  · simp only [MonoidHom.prod_apply, map_mul, Prod.mk_mul_mk, IsEquivariant.boundary_smul,
      (hv _).1, smul_mul', smul_inv', mul_smul]
    group
  · simp [(hv _).2, hl', Cocycle.apply_mul]
  · exact ZeroCocycle.ext (by simp [hh]) (Cocycle.ext fun g ↦ by simp [(hv g).2])

/-- A `G`-equivariant quasi-isomorphism of crossed modules, bijective on the kernels and on the
cokernels of the boundaries, induces a surjective map on `H⁰` when `H` is discrete and `G` acts
continuously on it. -/
theorem map_surjective (hk : Function.Bijective f.kerMap) (hc : Function.Bijective f.cokerMap) :
    Function.Surjective (map (ContinuousMonoidHom.id G) f hl hr) := by
  intro x'
  induction x' using induction_on with | mk z' =>
  obtain ⟨s, h, hsh⟩ := f.cokerMap_surjective_iff.mp hc.2 z'.elem
  -- Move `z'` within its class so that its element of `H'` is `f.right h`.
  obtain ⟨z, hz⟩ := exists_zeroCocycle_map_eq f hl hr hk hc.1
    (ZeroCocycle.coboundary G M' s⁻¹ * z') (h := h) (by simp [← hsh])
  refine ⟨mk z, ?_⟩
  have hs : mk (ZeroCocycle.coboundary G M' s⁻¹) = 1 :=
    mk_eq_one_iff.mpr ⟨s⁻¹, ZeroCocycle.coboundary_elem _, ZeroCocycle.coboundary_cocycle _⟩
  rw [map_mk, hz, map_mul, hs, one_mul]

/-- A `G`-equivariant quasi-isomorphism of crossed modules, bijective on the kernels and on the
cokernels of the boundaries, induces a bijection on `H⁰` when `H` is discrete and `G` acts
continuously on it. -/
theorem map_bijective (hk : Function.Bijective f.kerMap) (hc : Function.Bijective f.cokerMap) :
    Function.Bijective (map (ContinuousMonoidHom.id G) f hl hr) :=
  ⟨map_injective f hl hr hk hc.1, map_surjective f hl hr hk hc⟩

end Surjective

end H0

namespace H1

variable [TopologicalSpace H] [DiscreteTopology H] [ContinuousSMul G H] [TopologicalSpace H']
  [DiscreteTopology H'] [ContinuousSMul G H'] [ContinuousMul G]

omit [ContinuousSMul G T] [ContinuousSMul G T'] [M'.IsEquivariant G] [DiscreteTopology H']
  [ContinuousSMul G H'] in
/-- A `1`-cocycle of `M'` whose map to `H'` is the image of a continuous `p : G → H` lifts to a
`1`-cocycle of `M` with map `p`. -/
private theorem exists_oneCocycle_map_eq (hk : Function.Bijective f.kerMap)
    (hc : Function.Injective f.cokerMap) (y : OneCocycle G M') {p : G → H} (hp : Continuous p)
    (hpy : ∀ g, y.cochain g = f.right (p g)) :
    ∃ z : OneCocycle G M,
      z.map (ContinuousMonoidHom.id G) f hl hr continuous_of_discreteTopology = y := by
  have hl' (g : G) (t : T) : f.left (g • t) = g • f.left t := by simpa using hl g t
  have hr' (g : G) (h : H) : f.right (g • h) = g • f.right h := by simpa using hr g h
  have hinj := f.kerMap_injective_iff.mp hk.1
  obtain ⟨d, hdc, hd⟩ := exists_continuous_lift f hk hc
    (b := fun x : G × G ↦ p x.1 * x.1 • p x.2 * (p (x.1 * x.2))⁻¹)
    (c := fun x : G × G ↦ y.defect x.1 x.2)
    ((continuous_of_discreteTopology (f := fun q : H × H × H ↦ q.1 * q.2.1 * q.2.2⁻¹)).comp
      ((hp.comp continuous_fst).prodMk ((continuous_fst.smul (hp.comp continuous_snd)).prodMk
        (hp.comp continuous_mul)))) y.continuous_defect
    fun x ↦ by rw [y.boundary_defect]; simp [hpy, hr']
  have hd' (g k : G) := hd (g, k)
  refine ⟨⟨p, fun g k ↦ d (g, k), hp, hdc, fun g k ↦ (hd' g k).1,
    fun g k l ↦ hinj (Prod.ext ?_ ?_)⟩, ?_⟩
  · simp only [MonoidHom.prod_apply, map_mul, Prod.mk_mul_mk, boundary_act,
      IsEquivariant.boundary_smul, (hd' _ _).1, smul_mul', smul_inv', mul_smul, mul_assoc]
    group
  · simp only [MonoidHom.prod_apply, map_mul, Prod.mk_mul_mk, Hom.left_act, hl', (hd' _ _).2,
      ← hpy]
    exact y.defect_mul g k l
  · ext <;> simp [hpy, (hd' _ _).2]

omit [ContinuousSMul G H] [ContinuousSMul G H'] in
/-- Two `1`-cocycles of `M` whose images in `M'` differ by a gauge differ by a gauge. -/
private theorem exists_gauge_eq (hk : Function.Bijective f.kerMap)
    (hc : Function.Injective f.cokerMap) (hM : Continuous fun q : H × T ↦ M.act q.1 q.2)
    (hM' : Continuous fun q : H' × T' ↦ M'.act q.1 q.2) (x z : OneCocycle G M) (w' : C(G, T'))
    (hxz : z.map (ContinuousMonoidHom.id G) f hl hr continuous_of_discreteTopology =
      (x.map (ContinuousMonoidHom.id G) f hl hr continuous_of_discreteTopology).gauge hM' w') :
    ∃ w : C(G, T), z = x.gauge hM w := by
  have hinj := f.kerMap_injective_iff.mp hk.1
  have hp (g : G) : f.right (z.cochain g) = M'.boundary (w' g) * f.right (x.cochain g) := by
    simpa using congrFun (congrArg OneCocycle.cochain hxz) g
  obtain ⟨w, hwc, hw⟩ := exists_continuous_lift f hk hc
    (b := fun g ↦ z.cochain g * (x.cochain g)⁻¹)
    ((continuous_of_discreteTopology (f := fun q : H × H ↦ q.1 * q.2⁻¹)).comp
      (z.continuous_cochain.prodMk x.continuous_cochain)) w'.continuous fun g ↦ by simp [hp]
  have hzw (g : G) : z.cochain g = M.boundary (w g) * x.cochain g := by
    rw [(hw g).1, inv_mul_cancel_right]
  -- The image of the gauge of `x` by `w` is the image of `z`.
  have hmap : (x.gauge hM ⟨w, hwc⟩).map (ContinuousMonoidHom.id G) f hl hr
      continuous_of_discreteTopology =
        z.map (ContinuousMonoidHom.id G) f hl hr continuous_of_discreteTopology := by
    rw [hxz, OneCocycle.map_gauge _ _ _ _ _ hM hM']
    congr 1
    ext g
    simp [(hw g).2]
  refine ⟨⟨w, hwc⟩, OneCocycle.ext (funext fun g ↦ by
    rw [OneCocycle.gauge_cochain, ContinuousMap.coe_mk, hzw])
    (funext₂ fun g k ↦ hinj (Prod.ext ?_ ?_))⟩
  · simp only [MonoidHom.prod_apply]
    rw [z.boundary_defect, (x.gauge hM ⟨w, hwc⟩).boundary_defect]
    simp only [OneCocycle.gauge_cochain, ContinuousMap.coe_mk, hzw]
  · simpa only [MonoidHom.prod_apply, OneCocycle.map_defect, ContinuousMonoidHom.coe_id, id_eq]
      using (congrFun₂ (congrArg OneCocycle.defect hmap) g k).symm

/-- **Quasi-isomorphism invariance of `H¹`**: a `G`-equivariant morphism of crossed modules of
discrete groups with a continuous action of `G` that is bijective on the kernels and on the
cokernels of the boundaries induces a bijection on `H¹`. -/
theorem map_bijective (hk : Function.Bijective f.kerMap) (hc : Function.Bijective f.cokerMap) :
    Function.Bijective
      (map (ContinuousMonoidHom.id G) f hl hr continuous_of_discreteTopology) := by
  have hM : Continuous fun q : H × T ↦ M.act q.1 q.2 := continuous_of_discreteTopology
  have hM' : Continuous fun q : H' × T' ↦ M'.act q.1 q.2 := continuous_of_discreteTopology
  refine ⟨fun x₁ x₂ hx ↦ ?_, fun x' ↦ ?_⟩
  · induction x₁ using induction_on with | mk z₁ =>
    induction x₂ using induction_on with | mk z₂ =>
    rw [map_mk, map_mk] at hx
    obtain ⟨a', v', hp, hu⟩ := mk_eq_mk_iff.mp hx
    -- Write the twisting element `a'` of `H'` as `∂' s * f.right a`, which is
    -- `f.right a * ∂' s₀` for `s₀ = (f.right a)⁻¹ • s`.
    obtain ⟨s, a, rfl⟩ := f.cokerMap_surjective_iff.mp hc.2 a'
    have ha : f.right a * M'.boundary (M'.act (f.right a)⁻¹ s) = M'.boundary s * f.right a := by
      rw [boundary_act, inv_inv]
      group
    -- The image of `z₂` is a gauge of the image of the twist of `z₁` by `a`.
    have hY := OneCocycle.twist_boundary hM'
      ((z₁.twist a).map (ContinuousMonoidHom.id G) f hl hr continuous_of_discreteTopology)
      (M'.act (f.right a)⁻¹ s)
    obtain ⟨w, hw⟩ := exists_gauge_eq f hl hr hk hc.1 hM hM' (z₁.twist a) z₂ _ <| by
      rw [← OneCocycle.gauge_gauge, ← hY, OneCocycle.map_twist, OneCocycle.twist_twist, ha]
      exact OneCocycle.ext (funext fun g ↦ by rw [OneCocycle.gauge_cochain,
        OneCocycle.twist_cochain, hp]) (funext₂ fun g k ↦ by rw [OneCocycle.gauge_defect,
        OneCocycle.twist_defect, OneCocycle.twist_cochain, hu])
    rw [hw, mk_gauge, mk_twist]
  · induction x' using induction_on with | mk z' =>
    -- Write each element `h'` of `H'` as `∂' (t h') * f.right (h h')`.
    choose t h hth using f.cokerMap_surjective_iff.mp hc.2
    let w' : C(G, T') := ⟨fun g ↦ (t (z'.cochain g))⁻¹,
      (continuous_of_discreteTopology (f := fun h' ↦ (t h')⁻¹)).comp z'.continuous_cochain⟩
    obtain ⟨z, hz⟩ := exists_oneCocycle_map_eq f hl hr hk hc.1 (z'.gauge hM' w')
      (p := fun g ↦ h (z'.cochain g))
      ((continuous_of_discreteTopology (f := h)).comp z'.continuous_cochain) fun g ↦ by
        rw [OneCocycle.gauge_cochain, ContinuousMap.coe_mk, map_inv, inv_mul_eq_iff_eq_mul,
          hth]
    exact ⟨mk z, by rw [map_mk, hz, mk_gauge]⟩

end H1

end CrossedModule

end TauCeti
