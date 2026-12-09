/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.ProIsomorphism
public import TauCeti.Algebra.Category.ModuleCat.Tower.ProTorsion
public import TauCeti.RingTheory.Almost.ProZero

/-!
# `lim` and `lim¹` of almost-pro-zero towers

Let `S = (V, m)` be a basic setup. An almost-pro-zero tower of `V`-modules
(`TauCeti.Almost.BasicSetup.IsAlmostProZero`) is one in which every `ε ∈ m` kills, for every `n`,
some composite transition `Aₘ → Aₙ`. Its terms need not be almost zero, but its limit and its first
derived limit are: they are killed by every `ε ∈ m`. For the root setup of a compatible system of
`p`-power roots `t^{1/p^k}`, this says that `lim` and `lim¹` of a tower satisfying Bhatt's condition
are killed by every `t^{1/p^k}` (`TauCeti.Almost.BasicSetup.ofCompatibleRoots_isAlmostZero_iff`).

Consequently an almost-pro-isomorphism of towers, a morphism whose kernel and cokernel towers are
almost-pro-zero, induces almost isomorphisms on `lim` and on `lim¹`. This is how almost
pro-statements about towers, such as Bhatt's quantitative Riemann extension theorem comparing a
perfectoid ring modulo `tᵐ` with the tower of its functions on the rational subsets
`{|tⁿ| ≤ |g|}`, pass to inverse limits. For `lim`, the kernel is killed by every `ε ∈ m` directly,
while the cokernel involves both error towers and is killed by the products `a * b` with
`a, b ∈ m`, which generate `m` because `m * m = m`. For `lim¹` it is the other way round: the kernel
involves both error towers and is killed by these products, while the cokernel is killed by every
`ε ∈ m` directly.

## Main declarations

* `TauCeti.Almost.BasicSetup.IsAlmostProZero.isAlmostZero_lim`,
  `TauCeti.Almost.BasicSetup.IsAlmostProZero.isAlmostZero_limOne`: an almost-pro-zero tower has
  almost zero `lim` and `lim¹`.
* `TauCeti.Almost.BasicSetup.isAlmostIso_limMap_of_exact`: in a levelwise exact sequence
  `K → A → B → C` with almost-pro-zero `K` and `C`, the map `lim A → lim B` is an almost
  isomorphism.
* `TauCeti.Almost.BasicSetup.isAlmostIso_limOneMap_of_exact`: in a levelwise exact sequence
  `K → A → B → C → 0` (so `B → C` is levelwise surjective) with almost-pro-zero `K` and `C`, the
  map `lim¹ A → lim¹ B` is an almost isomorphism.
* `TauCeti.Almost.BasicSetup.isAlmostIso_limMap_of_almostProIsomorphism`,
  `TauCeti.Almost.BasicSetup.isAlmostIso_limOneMap_of_almostProIsomorphism`: an
  almost-pro-isomorphism of towers induces almost isomorphisms on `lim` and `lim¹`.

## References

* B. Bhatt, *On the direct summand conjecture and its derived variant*, Invent. Math. 212 (2018),
  §3, Definition 3.2 and Lemmas 3.4–3.5.
-/

public section

namespace TauCeti.Almost.BasicSetup

open CategoryTheory Limits Opposite ModuleTower

universe v u

variable {V : Type u} [CommRing V] {S : BasicSetup V}

/-- **The limit of an almost-pro-zero tower is almost zero** (Bhatt, Lemma 3.4). -/
theorem IsAlmostProZero.isAlmostZero_lim {F : ModuleTower.{v} V} (hF : S.IsAlmostProZero F) :
    S.IsAlmostZero F.lim :=
  isAlmostZero_iff.mpr fun ε hε x ↦ isTorsionBy_lim_of_isProTorsionBy
    ((isAlmostProZero_iff_forall_isProTorsionBy F).mp hF ε hε) (x := x)

/-- **The first derived limit of an almost-pro-zero tower is almost zero** (Bhatt, Lemma 3.4). -/
theorem IsAlmostProZero.isAlmostZero_limOne {F : ModuleTower.{v} V} (hF : S.IsAlmostProZero F) :
    S.IsAlmostZero F.limOne :=
  isAlmostZero_iff.mpr fun ε hε x ↦ isTorsionBy_limOne_of_isProTorsionBy
    ((isAlmostProZero_iff_forall_isProTorsionBy F).mp hF ε hε) (x := x)

section Exact

variable {K F G C : ModuleTower.{v} V} {i : K ⟶ F} {f : F ⟶ G} {g : G ⟶ C}

/-- In a levelwise exact sequence `K → A → B → C` of towers with `K` and `C` almost-pro-zero,
the map `lim A → lim B` is an almost isomorphism. -/
theorem isAlmostIso_limMap_of_exact
    (hif : ∀ n, Function.Exact (i.app (op n)).hom (f.app (op n)).hom)
    (hfg : ∀ n, Function.Exact (f.app (op n)).hom (g.app (op n)).hom)
    (hK : S.IsAlmostProZero K) (hC : S.IsAlmostProZero C) : S.IsAlmostIso (limMap f) := by
  rw [isAlmostProZero_iff_forall_isProTorsionBy] at hK hC
  refine isAlmostIso_iff.mpr
    ⟨isAlmostZero_iff.mpr fun ε hε x ↦ Subtype.ext ?_, isAlmostZero_iff.mpr fun ε hε q ↦ ?_⟩
  · rw [Submodule.coe_smul, Submodule.coe_zero]
    exact smul_eq_zero_of_limMap_eq_zero hif (hK ε hε) (LinearMap.mem_ker.mp x.property)
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact S.mul_induction_on (p := fun ε ↦ ε • y ∈ LinearMap.range (limMap f)) hε
      (fun a ha b hb ↦ smul_mem_range_limMap hif hfg (hK a ha) (hC b hb) y)
      fun _ _ h₁ h₂ ↦ by rw [add_smul]; exact add_mem h₁ h₂

/-- In a levelwise exact sequence `K → A → B → C → 0` of towers with `K` and `C`
almost-pro-zero, the map `lim¹ A → lim¹ B` is an almost isomorphism. -/
theorem isAlmostIso_limOneMap_of_exact
    (hif : ∀ n, Function.Exact (i.app (op n)).hom (f.app (op n)).hom)
    (hfg : ∀ n, Function.Exact (f.app (op n)).hom (g.app (op n)).hom)
    (hg : ∀ n, Function.Surjective (g.app (op n)).hom)
    (hK : S.IsAlmostProZero K) (hC : S.IsAlmostProZero C) : S.IsAlmostIso (limOneMap f) := by
  rw [isAlmostProZero_iff_forall_isProTorsionBy] at hK hC
  refine isAlmostIso_iff.mpr
    ⟨isAlmostZero_iff.mpr fun ε hε x ↦ Subtype.ext ?_, isAlmostZero_iff.mpr fun ε hε q ↦ ?_⟩
  · rw [Submodule.coe_smul, Submodule.coe_zero]
    exact S.mul_induction_on (p := fun ε ↦ ε • (x : F.limOne) = 0) hε
      (fun a ha b hb ↦ smul_eq_zero_of_limOneMap_eq_zero hif hfg (hK a ha) (hC b hb)
        x.property)
      fun _ _ h₁ h₂ ↦ by rw [add_smul, h₁, h₂, add_zero]
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact smul_mem_range_limOneMap hfg hg (hC ε hε) y

end Exact

section AlmostProIsomorphism

variable {F G : ModuleTower.{v} V}

/-- **An almost-pro-isomorphism of towers induces an almost isomorphism on limits** (Bhatt,
Lemma 3.5, for towers of modules). -/
theorem isAlmostIso_limMap_of_almostProIsomorphism (f : F ⟶ G)
    (hf : S.almostProIsomorphisms ℕᵒᵖ (ModuleCat.{v} V) f) : S.IsAlmostIso (limMap f) :=
  isAlmostIso_limMap_of_exact (exact_kernel_ι_app f) (exact_cokernel_π_app f)
    ((almostProIsomorphisms_iff f).mp hf).1 ((almostProIsomorphisms_iff f).mp hf).2

/-- **An almost-pro-isomorphism of towers induces an almost isomorphism on first derived limits**
(Bhatt, Lemma 3.5, for towers of modules). -/
theorem isAlmostIso_limOneMap_of_almostProIsomorphism (f : F ⟶ G)
    (hf : S.almostProIsomorphisms ℕᵒᵖ (ModuleCat.{v} V) f) : S.IsAlmostIso (limOneMap f) :=
  isAlmostIso_limOneMap_of_exact (exact_kernel_ι_app f) (exact_cokernel_π_app f)
    (cokernel_π_app_surjective f) ((almostProIsomorphisms_iff f).mp hf).1
    ((almostProIsomorphisms_iff f).mp hf).2

end AlmostProIsomorphism

end TauCeti.Almost.BasicSetup
