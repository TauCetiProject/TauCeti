/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.EigenQuotient
public import TauCeti.RepresentationTheory.PeriodRing.Admissible

/-!
# Admissibility of eigenquotients

Let `G` act on a commutative `F`-algebra `B` and let `E` be a ring of `G`-invariant scalars of
`B`. If equivariant `F`-linear maps `f j : V j → W` from representations `ρ j` to a representation
`σ` have images spanning `W` over `F`, and every comparison map `(ρ j).periodComparison B E` is
surjective, then so is `σ.periodComparison B E`
(`Representation.periodComparison_surjective_of_span_eq_top`): the image of `D_B(V j)` under the
base change of `f j` consists of period invariants of `σ`, so `1 ⊗ f j v` lies in the range of the
comparison map of `σ`, and these elements span `B ⊗[F] W` over `B`. This generalises
`Representation.periodComparison_surjective_of_surjective` from one surjection to a spanning family.

For an eigenquotient `F i : V i → Q` (`TauCeti.IsEigenQuotient`) of representations `ρ i` over `K`,
with values in a representation `r` on an `L`-module `Q`, the `K`-linear maps `x ↦ l • F i x`
(`l : L`) are equivariant and their images span `Q` over `K`. Hence the comparison map of `r`, read
as a representation over `K`, is surjective as soon as those of all `ρ i` are
(`TauCeti.IsEigenQuotient.periodComparison_surjective`). For a regular period ring `B` over a field
`K`, with field of invariants `E`, the comparison maps are injective, so bijectivity
(`B`-admissibility) passes from the `ρ i` to `r`
(`TauCeti.IsEigenQuotient.periodComparison_bijective`). For `B = B_cris` this says that the
eigenquotient of crystalline representations is crystalline. No hypothesis on the image of `Γ` in
a Galois group is needed in this abstract form: crystallinity is the bijectivity of the comparison
map for whatever action of `Γ` on `B` is given.

## Main results

* `Representation.periodComparison_surjective_of_span_eq_top`: spanning families of equivariant
  maps preserve surjectivity of `periodComparison`.
* `TauCeti.IsEigenQuotient.periodComparison_surjective`,
  `TauCeti.IsEigenQuotient.periodComparison_bijective`: surjectivity and bijectivity of
  `periodComparison` pass to an eigenquotient.

## Attribution

* Adapts the theorem `New.Variety.IsEigenQuotient.isCrystalline` in
  `grh/src/Lib/Shimura/Eigenspace.lean` of https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC); the
  proofs here were written independently.
-/

public section

open TensorProduct

namespace Representation

variable {F G : Type*} (B : Type*) [CommSemiring F] [CommSemiring B] [Algebra F B] [Monoid G]
  [MulSemiringAction G B] [SMulCommClass G F B] (E : Type*) [CommSemiring E] [Algebra E B]
  [SMulCommClass G E B]

/-- If equivariant maps `f j : V j → W` from representations `ρ j` to `σ` have images spanning
`W`, and every `(ρ j).periodComparison B E` is surjective, then `σ.periodComparison B E` is
surjective. -/
theorem periodComparison_surjective_of_span_eq_top {ι : Type*} {V : ι → Type*}
    [∀ j, AddCommMonoid (V j)] [∀ j, Module F (V j)] {ρ : ∀ j, Representation F G (V j)}
    {W : Type*} [AddCommMonoid W] [Module F W] {σ : Representation F G W}
    (f : ∀ j, V j →ₗ[F] W) (hf : ∀ j g v, f j (ρ j g v) = σ g (f j v))
    (hspan : Submodule.span F (⋃ j, Set.range (f j)) = ⊤)
    (h : ∀ j, Function.Surjective ((ρ j).periodComparison B E)) :
    Function.Surjective (σ.periodComparison B E) := by
  -- The vectors `w` with `1 ⊗ w` in the range of the comparison map form an `F`-submodule.
  let S : Submodule F W :=
    ((LinearMap.range (σ.periodComparison B E)).restrictScalars F).comap
      (TensorProduct.mk F B W 1)
  have hS : ⊤ ≤ S := by
    rw [← hspan, Submodule.span_le]
    intro w hw
    obtain ⟨j, v, rfl⟩ := Set.mem_iUnion.1 hw
    let p : (ρ j).IntertwiningMap σ :=
      LinearMap.intertwiningMap_of_isIntertwiningMap _ _ (f j) (hf j)
    obtain ⟨z, hz⟩ := h j ((1 : B) ⊗ₜ[F] v)
    refine ⟨(periodInvariants.map B E p).baseChange B z, ?_⟩
    rw [← baseChange_periodComparison_apply, hz]
    rfl
  exact periodComparison_surjective_of_one_tmul_mem_range σ fun w ↦ hS Submodule.mem_top

end Representation

namespace TauCeti

variable {K L Γ S ι : Type*} {V : ι → Type*}

section Semiring

variable [CommSemiring K] [CommSemiring L] [Algebra K L]
  [Monoid Γ] [∀ i, AddCommMonoid (V i)] [∀ i, Module K (V i)]
  {ρ : ∀ i, Representation K Γ (V i)} {T : ∀ i, S → Module.End K (V i)} {θ : S → L}
  {Q : Type*} [AddCommMonoid Q] [Module L Q] [Module K Q] [IsScalarTower K L Q]
  {r : Representation L Γ Q} {F : ∀ i, V i →ₗ[K] Q}

/-- The images of the `K`-linear maps `x ↦ l • F i x`, for `l : L`, of an eigenquotient span its
module over `K`. -/
theorem IsEigenQuotient.span_range_smul_eq_top (h : IsEigenQuotient ρ T θ r F) :
    Submodule.span K
      (⋃ p : L × ι, Set.range ((LinearMap.lsmul L Q p.1).restrictScalars K ∘ₗ F p.2)) = ⊤ := by
  have htop := Submodule.span_smul_of_span_eq_top (R := K) (Submodule.span_univ (R := K) (M := L))
    (⋃ i, Set.range (F i))
  rw [h.span_eq_top, Submodule.restrictScalars_top] at htop
  refine eq_top_iff.2 (htop ▸ Submodule.span_mono ?_)
  rintro _ ⟨l, -, _, hx, rfl⟩
  obtain ⟨i, v, rfl⟩ := Set.mem_iUnion.1 hx
  exact Set.mem_iUnion.2 ⟨(l, i), v, rfl⟩

variable (B : Type*) [CommSemiring B] [Algebra K B] [MulSemiringAction Γ B] [SMulCommClass Γ K B]
  (E : Type*) [CommSemiring E] [Algebra E B] [SMulCommClass Γ E B]

/-- If the comparison maps of all `ρ i` are surjective, so is that of an eigenquotient `r`, read
as a representation over `K`. -/
theorem IsEigenQuotient.periodComparison_surjective (h : IsEigenQuotient ρ T θ r F)
    (hρ : ∀ i, Function.Surjective ((ρ i).periodComparison B E)) :
    Function.Surjective ((r.restrictScalars K).periodComparison B E) :=
  Representation.periodComparison_surjective_of_span_eq_top B E (ρ := fun p : L × ι ↦ ρ p.2)
    (fun p ↦ (LinearMap.lsmul L Q p.1).restrictScalars K ∘ₗ F p.2)
    (fun p g v ↦ by simp [h.map_apply]) h.span_range_smul_eq_top fun p ↦ hρ p.2

end Semiring

variable [Field K] [CommRing L] [Algebra K L] [Monoid Γ] [∀ i, AddCommGroup (V i)]
  [∀ i, Module K (V i)] {ρ : ∀ i, Representation K Γ (V i)} {T : ∀ i, S → Module.End K (V i)}
  {θ : S → L} {Q : Type*} [AddCommGroup Q] [Module L Q] [Module K Q] [IsScalarTower K L Q]
  {r : Representation L Γ Q} {F : ∀ i, V i →ₗ[K] Q} {B : Type*} [CommRing B] [Algebra K B]
  [MulSemiringAction Γ B] [SMulCommClass Γ K B] {E : Type*} [Field E] [Algebra E B]
  [SMulCommClass K E B] [SMulCommClass Γ E B]

/-- For a regular period ring `B` with field of invariants `E`, if the comparison maps of all
`ρ i` are bijective (the `ρ i` are `B`-admissible), so is that of an eigenquotient `r`, read as a
representation over `K`. For `B = B_cris`: an eigenquotient of crystalline representations is
crystalline. -/
theorem IsEigenQuotient.periodComparison_bijective (h : IsEigenQuotient ρ T θ r F)
    (hB : IsRegularPeriodRing K E Γ B)
    (hρ : ∀ i, Function.Bijective ((ρ i).periodComparison B E)) :
    Function.Bijective ((r.restrictScalars K).periodComparison B E) :=
  ⟨(r.restrictScalars K).periodComparison_injective hB,
    h.periodComparison_surjective B E fun i ↦ (hρ i).2⟩

end TauCeti
