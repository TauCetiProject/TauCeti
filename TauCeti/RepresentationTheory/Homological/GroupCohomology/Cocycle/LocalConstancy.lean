/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Ribet
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Selmer.Cohomology

import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.LocallyConstant

/-!
# Local constancy of Ribet cocycles

Let `O` be a commutative noetherian ring, `p ∈ O`, `M` a finite `O`-module, `z : G → M` a map and
`V` an `O`-module in which every element is killed by a power of `p` (for a discrete valuation
ring with uniformiser `p`: `(O / a)^d` with `a ≠ 0`, or `(K / O)^d`). A map `c : G → V` obeying
every scalar relation of `z` (`∑_g θ_g • c(g) = 0` whenever `∑_g θ_g • z(g) = 0`), such as a Ribet
cocycle (`TauCeti.ribetCocycles`), depends only on `z(g)` modulo some `p ^ k M`
(`TauCeti.exists_forall_apply_eq_apply_of_isTorsion'`, from the Artin–Rees lemma).

Hence, if `G` is a topological space and the reductions of `z` modulo every `p ^ k M` are locally
constant on a subset `D ⊆ G`, then `c` is locally constant on `D`. For a finite family of
matrix-valued maps `u_x : G → GL_n(O)` and `z(g) = (u_x(g) - 1)_x`, it suffices that the
reductions of each `u_x` to `GL_n(O / p ^ (m + 1))` are locally constant on `D`
(`Matrix.GeneralLinearGroup.isLocallyConstant_domRestrict_mkQ_of_forall_isLocallyConstant_map`);
by `Matrix.GeneralLinearGroup.forall_continuous_adicTopology_apply_iff` this says that the entries
of the `u_x` are `(p)`-adically continuous on `D`. A map `ρ : G → GL_d(O)` obeying every scalar
relation of the `u_x` then has locally constant reductions as well.

On all of `G`, every Ribet cocycle is thus locally constant: the Ribet cocycles are the Selmer
module of cocycles whose relations are those of `z` (`TauCeti.cocycleSelmerModule`), they are
continuous cocycles, and the class map of that Selmer module (`TauCeti.cocycleSelmerModuleToH1`)
sends them to a submodule of the continuous cohomology `H¹(G, V)`. Its classes restrict to `0` on
every subgroup on which `z` vanishes, for the family `(u_x(g) - 1)_x` on every subgroup on which all
the `u_x` are trivial.

## Main results

* `TauCeti.isLocallyConstant_domRestrict_of_isTorsion'`: for `O` noetherian, `M` finite and `V`
  killed elementwise by powers of `p`, if the reductions of `z` modulo every `p ^ k M` are locally
  constant on `D`, so is every map obeying the scalar relations of `z`.
* `TauCeti.isLocallyConstant_domRestrict_of_mem_ribetCocycles`: a Ribet cocycle of the family
  `(u_x(g) - 1)_x`, with values killed elementwise by powers of `p`, is locally constant on every
  `D` on which the `u_x` have locally constant reductions.
* `TauCeti.isLocallyConstant_domRestrict_map_of_linearCombination_eq_zero`: a map
  `ρ : G → GL_d(O)` obeying every scalar relation of the `u_x` has locally constant reductions on
  such a `D`.
* `TauCeti.ribetCocycles_eq_cocycleSelmerModule`: if the reductions of `z` are locally constant on
  `G`, the Ribet cocycles are the Selmer module of cocycles cut out by the relations of `z`.
* `TauCeti.mem_Z1_of_mem_ribetCocycles`: they are then continuous `1`-cocycles.
* `TauCeti.explicitRes1_eq_zero_of_mem_range_cocycleSelmerModuleToH1`: the classes of these
  cocycles in continuous `H¹(G, V)` restrict to `0` on every subgroup on which `z` vanishes.

## References

* K. A. Ribet, *A modular construction of unramified p-extensions of Q(μ_p)*, Invent. Math. 34
  (1976), 151–162.
* M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*, Addison-Wesley, 1969,
  Chapter 10 (the Artin–Rees lemma).
* Compare the folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207.
-/

public section

open Matrix TauCeti.ContCohomology

namespace TauCeti

section Torsion

variable {G O M V : Type*} [CommRing O] [IsNoetherianRing O] [AddCommGroup M] [Module O M]
  [Module.Finite O M] [AddCommGroup V] [Module O V] {z : G → M} {c : G → V} {p : O}
  [TopologicalSpace G]

/-- **Maps obeying the scalar relations are locally constant where `z` is, modulo powers of `p`.**
Over a noetherian ring, let `z` take values in a finite module `M`, let `D ⊆ G` be a subset of a
topological space on which the reductions of `z` modulo every `p ^ k M` are locally constant, and
let each element of `V` be killed by some power of `p`. Then every `c : G → V` obeying the scalar
relations of `z` is locally constant on `D`. -/
theorem isLocallyConstant_domRestrict_of_isTorsion' {D : Set G}
    (hz : ∀ k : ℕ, IsLocallyConstant
      (D.domRestrict fun g ↦ (Ideal.span {p} ^ k • ⊤ : Submodule O M).mkQ (z g)))
    (hV : Module.IsTorsion' V (Submonoid.powers p))
    (hrel : ∀ θ : G →₀ O, Finsupp.linearCombination O z θ = 0 →
      Finsupp.linearCombination O c θ = 0) :
    IsLocallyConstant (D.domRestrict c) := by
  obtain ⟨k, hk⟩ := exists_forall_apply_eq_apply_of_isTorsion' hV hrel
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (hz k) g] with h hh
  -- `hh` says that `z(h)` and `z(g)` have the same image in `M ⧸ p ^ k M`.
  exact hk _ _ ((Submodule.Quotient.eq _).mp hh)

end Torsion

section Matrix

variable {G X O n : Type*} [TopologicalSpace G] [Finite X] [CommRing O] [IsNoetherianRing O]
  [Fintype n] [DecidableEq n] {u : X → G → GL n O} {p : O} {D : Set G}

/-- **Ribet cocycles are locally constant.** Let `O` be noetherian, `u_x : G → GL_n(O)` a finite
family of maps on a topological space with a multiplication whose reductions to
`GL_n(O / p ^ (m + 1))` are locally constant on `D ⊆ G` for every `m`, and `V` an `O`-module
whose elements are each killed by some power of `p`. Then every Ribet cocycle relative to
`(u_x(g) - 1)_x` with values in `V` is locally constant on `D`. -/
theorem isLocallyConstant_domRestrict_of_mem_ribetCocycles [Mul G] {A V : Type*} [Semiring A]
    [Algebra O A] [AddCommGroup V] [Module A V] [Module O V] [IsScalarTower O A V]
    (hu : ∀ x m, IsLocallyConstant (D.domRestrict fun g ↦
      GeneralLinearGroup.map (Ideal.Quotient.mk (Ideal.span {p} ^ (m + 1))) (u x g)))
    (hV : Module.IsTorsion' V (Submonoid.powers p)) {ρ : G → A} {T : Set G} {c : G → V}
    (hc : c ∈ ribetCocycles O V (fun g x ↦ (u x g : Matrix n n O) - 1) ρ T) :
    IsLocallyConstant (D.domRestrict c) := by
  refine isLocallyConstant_domRestrict_of_isTorsion' (fun k ↦ ?_) hV
    fun θ hθ ↦ linearCombination_eq_zero_of_mem_ribetCocycles hc hθ
  -- The reduction of `(u_x(g) - 1)_x` is that of `(u_x(g))_x` minus a constant.
  have h := (GeneralLinearGroup.isLocallyConstant_domRestrict_mkQ_of_forall_isLocallyConstant_map
    hu k).sub (IsLocallyConstant.const ((Ideal.span {p} ^ k • ⊤ :
      Submodule O (X → Matrix n n O)).mkQ fun _ ↦ 1))
  -- The two functions on `D` agree pointwise by `map_sub` for the quotient map.
  convert h using 1
  funext g
  simp only [Set.domRestrict_apply, Pi.sub_apply]
  exact map_sub _ _ _

/-- **Reductions of a map obeying the relations of the family.** Let `O` be noetherian and
`u_x : G → GL_n(O)` a finite family whose reductions to `GL_n(O / p ^ (m + 1))` are locally
constant on `D` for every `m`. If `ρ : G → GL_d(O)` obeys every scalar relation of the `u_x`
(`∑_g θ_g ρ(g) = 0` whenever `∑_g θ_g u_x(g) = 0` for every `x`), then the reductions of `ρ` to
`GL_d(O / p ^ (m + 1))` are locally constant on `D` as well. -/
theorem isLocallyConstant_domRestrict_map_of_linearCombination_eq_zero {d : Type*} [Fintype d]
    [DecidableEq d] {ρ : G → GL d O}
    (hu : ∀ x m, IsLocallyConstant (D.domRestrict fun g ↦
      GeneralLinearGroup.map (Ideal.Quotient.mk (Ideal.span {p} ^ (m + 1))) (u x g)))
    (hρ : ∀ θ : G →₀ O, Finsupp.linearCombination O (fun g x ↦ (u x g : Matrix n n O)) θ = 0 →
      Finsupp.linearCombination O (fun g ↦ (ρ g : Matrix d d O)) θ = 0) (m : ℕ) :
    IsLocallyConstant (D.domRestrict fun g ↦
      GeneralLinearGroup.map (Ideal.Quotient.mk (Ideal.span {p} ^ (m + 1))) (ρ g)) := by
  let J := Ideal.span {p} ^ (m + 1)
  let f := (Ideal.Quotient.mkₐ O J).mapMatrix (m := d)
  -- The reduction `g ↦ ρ(g) mod J` obeys the relations of the `u_x` and is killed by `p ^ (m + 1)`.
  have hp : Ideal.Quotient.mk J (p ^ (m + 1)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self p) _)
  have hV : Module.IsTorsion' (Matrix d d (O ⧸ J)) (Submonoid.powers p) := fun v ↦
    ⟨⟨p ^ (m + 1), m + 1, rfl⟩, by ext i j; simp [Submonoid.smul_def, Algebra.smul_def, hp]⟩
  have hrel (θ : G →₀ O)
      (hθ : Finsupp.linearCombination O (fun g x ↦ (u x g : Matrix n n O)) θ = 0) :
      Finsupp.linearCombination O (fun g ↦ f (ρ g)) θ = 0 := by
    have h := Finsupp.apply_linearCombination O f.toLinearMap (fun g ↦ (ρ g : Matrix d d O)) θ
    rw [hρ θ hθ, map_zero] at h
    exact h.symm
  have h := isLocallyConstant_domRestrict_of_isTorsion'
    (GeneralLinearGroup.isLocallyConstant_domRestrict_mkQ_of_forall_isLocallyConstant_map hu)
    hV hrel
  -- An invertible matrix is determined by its entries, and the entries of the reduction of `ρ(g)`
  -- in `GL_d(O ⧸ J)` are those of `f(ρ(g))`.
  refine IsLocallyConstant.desc _ Units.val ?_ Units.val_injective
  convert h using 1
  funext g
  ext i j
  simp [f, J, Set.domRestrict_apply]

end Matrix

section Continuous

variable {G O M A V : Type*} [Mul G] [TopologicalSpace G] [CommRing O] [IsNoetherianRing O]
  [AddCommGroup M] [Module O M] [Module.Finite O M] [Semiring A] [Algebra O A] [AddCommGroup V]
  [Module A V] [Module O V] [IsScalarTower O A V] {z : G → M} {p : O}

/-- **Ribet cocycles are the locally constant Ribet cocycles.** Over a noetherian ring, if `z`
takes values in a finite module `M` and its reductions modulo every `p ^ k M` are locally constant
on `G`, and every element of `V` is killed by some power of `p`, then the Ribet cocycles
relative to `z` vanishing on `T` form the Selmer module of cocycles vanishing on `T` whose
relations are the scalar relations of `z`, read in `A`. -/
theorem ribetCocycles_eq_cocycleSelmerModule
    (hz : ∀ k : ℕ, IsLocallyConstant fun g ↦ (Ideal.span {p} ^ k • ⊤ : Submodule O M).mkQ (z g))
    (hV : Module.IsTorsion' V (Submonoid.powers p)) (ρ : G → A) (T : Set G) :
    ribetCocycles O V z ρ T = cocycleSelmerModule O V ρ T
      (Finsupp.mapRange.linearMap (Algebra.linearMap O A) ''
        LinearMap.ker (Finsupp.linearCombination O z)) := by
  ext c
  rw [mem_cocycleSelmerModule_iff_isLocallyConstant_and_mem_ribetCocycles]
  refine ⟨fun hc ↦ ⟨?_, hc⟩, And.right⟩
  have h := isLocallyConstant_domRestrict_of_isTorsion' (D := Set.univ)
    (fun k ↦ (hz k).comp_continuous continuous_subtypeVal) hV
    fun θ hθ ↦ linearCombination_eq_zero_of_mem_ribetCocycles hc hθ
  exact h.comp_continuous (continuous_id.subtype_mk fun _ ↦ Set.mem_univ _)

/-- **Ribet cocycles are continuous cocycles.** Under the hypotheses of
`TauCeti.ribetCocycles_eq_cocycleSelmerModule`, if `V` is a topological group on which `ρ`
realises an action of `G`, every Ribet cocycle relative to `z` is a continuous `1`-cocycle. -/
theorem mem_Z1_of_mem_ribetCocycles [TopologicalSpace V] [IsTopologicalAddGroup V]
    [DistribSMul G V] {ρ : G → A} (hρ : ∀ (g : G) (v : V), ρ g • v = g • v)
    (hz : ∀ k : ℕ, IsLocallyConstant fun g ↦ (Ideal.span {p} ^ k • ⊤ : Submodule O M).mkQ (z g))
    (hV : Module.IsTorsion' V (Submonoid.powers p)) {T : Set G} {c : G → V}
    (hc : c ∈ ribetCocycles O V z ρ T) : c ∈ Z1 G V :=
  mem_Z1_of_mem_cocycleSelmerModule hρ (ribetCocycles_eq_cocycleSelmerModule hz hV ρ T ▸ hc)

end Continuous

section Unramified

variable {G O M A V : Type*} [Group G] [TopologicalSpace G] [CommSemiring O] [AddCommMonoid M]
  [Module O M] [Semiring A] [Algebra O A] [AddCommGroup V] [Module A V] [Module O V]
  [IsScalarTower O A V] [TopologicalSpace V] [IsTopologicalAddGroup V] [DistribMulAction G V]
  [ContinuousSMul G V] [SMulCommClass G O V] [ContinuousConstSMul O V]

/-- **Classes of Ribet cocycles are unramified where `z` vanishes.** The classes in continuous
`H¹(G, V)` of the Selmer module of cocycles whose relations are the scalar relations of `z`
restrict to `0` on every subgroup `J` on which `z` vanishes. For `z(g) = (u_x(g) - 1)_x`, `J` is
any subgroup on which every `u_x` is trivial. -/
theorem explicitRes1_eq_zero_of_mem_range_cocycleSelmerModuleToH1 {z : G → M} {ρ : G → A}
    {T : Set G} (hρ : ∀ (g : G) (v : V), ρ g • v = g • v) {J : Subgroup G}
    (hJ : ∀ g ∈ J, z g = 0) {x : H1 G V}
    (hx : x ∈ LinearMap.range (cocycleSelmerModuleToH1 O V ρ T
      (Finsupp.mapRange.linearMap (Algebra.linearMap O A) ''
        LinearMap.ker (Finsupp.linearCombination O z)) hρ)) :
    explicitRes1 G V J x = 0 := by
  obtain ⟨c, rfl⟩ := hx
  have hc := (mem_cocycleSelmerModule_iff_isLocallyConstant_and_mem_ribetCocycles.mp c.property).2
  -- The restriction of the cocycle to `J` is the zero function, the coboundary of `0`.
  rw [cocycleSelmerModuleToH1_apply, explicitRes1_mk, H1pi_eq_zero_iff, mem_B1_iff]
  exact ⟨0, fun g ↦ by
    simp [cocyclesMap1_apply, apply_eq_zero_of_mem_ribetCocycles_of_eq_zero hc (hJ g g.property)]⟩

end Unramified

end TauCeti
