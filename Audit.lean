import Solution
import Lean

/-!
# Audit

Part of the formalization of *Gauss's first proof of Quadratic Reciprocity,
remastered* by David B. Leep and Paul Pollack (paper/gauss-reciprocity.pdf).

Dependency and axiom checks for the formalized results in Sections 2–4.
-/

open Lean in
/-- Walk proof bodies as well as types, starting at the published theorem. -/
private partial def dependencies (env : Environment) (todo : List Name)
    (seen : NameSet := {}) : NameSet := Id.run do
  match todo with
  | [] => return seen
  | decl :: rest =>
    if seen.contains decl then return dependencies env rest seen
    let some info := env.find? decl | panic! "unknown declaration in proof"
    return dependencies env (info.getUsedConstantsAsSet.toList ++ rest) (seen.insert decl)

open Lean in
run_cmd do
  let env ← importModules #[{module := `Solution, importAll := true}] {}
  let used := dependencies env [``Gauss.quadratic_reciprocity]
  for required in [``Gauss.supplementary_neg_one, ``Gauss.supplementary_two,``Gauss.representative_coprime, ``Gauss.small_quotient, ``Gauss.engine,
      ``Gauss.auxiliary, ``Gauss.tate, ``Gauss.factorial_contradiction] do
    unless used.contains required do throwError "Missing manuscript step: {required}"
  for forbidden in [``legendreSym.at_neg_one, ``legendreSym.at_two, ``jacobiSym.at_neg_one,
      ``jacobiSym.at_two, ``quadraticChar_neg_one, ``quadraticChar_two] do
    if used.contains forbidden then throwError "Imported supplementary law: {forbidden}"
  for decl in used do
    if !(``Gauss.quadratic_reciprocity).isPrefixOf decl && decl.toString.contains "quadratic_reciprocity" then
      throwError "Unexpected reciprocity input: {decl}"
    if let some (.axiomInfo _) := env.find? decl then
      unless [`propext, `Classical.choice, `Quot.sound].contains decl do
        throwError "Unexpected axiom: {decl}"
  logInfo m!"Checked {used.size} transitive dependencies."

#print axioms Gauss.quadratic_reciprocity
#print axioms Gauss.supplementary_neg_one
#print axioms Gauss.supplementary_two
