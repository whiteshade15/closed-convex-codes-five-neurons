/- Contrôles de non-vacuité : les hypothèses combinatoires sont satisfaites par les codes minimaux
de Goldrup et Phillipson, et `FatRealizable` a un exemple. -/
import C10Codes.Ajout

open Set

/-- Codes minimaux (mots obligatoires et mot vide). -/
def min10 : Finset (Finset (Fin 5)) :=
  {∅, {0}, {1}, {4}, {0, 1}, {0, 2}, {1, 3}, {2, 3}, {0, 2, 3}, {0, 2, 4}, {1, 2, 3}, {1, 3, 4}}
def min6 : Finset (Finset (Fin 5)) :=
  {∅, {3}, {0, 1}, {0, 4}, {1, 2}, {0, 1, 2}, {0, 1, 4}, {0, 3, 4}, {1, 2, 3}}
def min15 : Finset (Finset (Fin 5)) :=
  {∅, {0, 1}, {1, 2}, {2, 3}, {3, 4}, {0, 4}, {0, 1, 2}, {0, 1, 4}, {0, 3, 4}, {1, 2, 3}, {2, 3, 4}}

example : (∀ c ∈ min10, ∃ F ∈ facets10, c ⊆ F) ∧ (∀ F ∈ facets10, F ∈ min10) ∧
    {2} ∉ min10 ∧ {3} ∉ min10 := by decide
example : (∀ c ∈ min6, ∃ F ∈ facets6, c ⊆ F) ∧ (∀ F ∈ facets6, F ∈ min6) ∧
    {0} ∉ min6 ∧ {1} ∉ min6 := by decide
example : (∀ c ∈ min15, ∃ F ∈ facets15, c ⊆ F) ∧ (∀ F ∈ facets15, F ∈ min15) ∧
    ∀ k : Fin 5, {k} ∉ min15 := by decide

/-- Nombres de codes exclus : parties des mots facultatifs vérifiant la condition. Seuls les singletons
comptent ; les autres mots facultatifs sont libres (C10 : 6, C6 : 8, C15 : 5). -/
example : (Finset.univ.filter (fun S : Finset (Fin 5) => ∃ k : Fin 5, k ∉ S ∧ k + 1 ∉ S)).card * 2 ^ 5
    = 672 := by decide

/-- `FatRealizable` n'est pas vide : cinq fois la droite entière réalise le code {12345}. -/
example : FatRealizable {Finset.univ} {Finset.univ} := by
  have hw : ∀ p : ℝ, word (fun _ => (univ : Set ℝ)) p = Finset.univ := by
    intro p; ext i; simp [mem_word]
  refine ⟨ℝ, inferInstance, inferInstance, inferInstance, fun _ => univ,
    fun _ => isClosed_univ, fun _ => convex_univ, ?_, ?_⟩
  · intro c _
    constructor
    · intro h; exact ⟨0, by rw [hw]; exact h.symm⟩
    · rintro ⟨p, hp⟩; rw [hw] at hp; exact hp.symm
  · intro α hα
    have : {p : ℝ | word (fun _ => (univ : Set ℝ)) p = α} = univ := by
      ext p; simp only [Set.mem_ofPred_eq, hw, mem_univ, iff_true]; exact hα.symm
    rw [this, interior_univ]; exact univ_nonempty
