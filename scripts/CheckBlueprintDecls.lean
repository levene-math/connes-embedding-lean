/-
Copyright (c) 2026 Rupert Levene. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rupert Levene
-/
module

public import Lean

/-! # The blueprint's declaration checker

`lake exe checkdecls blueprint/lean_decls` checks that every name a `\lean{}` tag of the
blueprint cites is a declaration of the built libraries. `leanblueprint web` writes the list,
one name per line.

This is the project's own executable, not the `PatrickMassot/checkdecls` dependency, for the
reasons recorded in `lakefile.toml`. It imports `NonmatricialTrace` (the library, with MIPRE
below it) and `NonmatricialTrace.Solution`, which declares the Challenge names. It does not
import `NonmatricialTrace.Challenge`, which declares the same names as the Solution.

The import is at `OLeanLevel.exported`, as the compiler's own `import` of a `module` is, and not
at the default `.private`: at the default level the importer maps five files per module and the
closure with Mathlib exceeds the 65,530 memory mappings a Linux process may hold by default.
The exported data holds every declaration of a `public section`, where every cited name lives.
-/

@[expose] public section

open Lean

/-- The non-blank lines of a `lean_decls` file, numbered from one. -/
def declLines (contents : String) : Array (Nat × String) := Id.run do
  let mut out := #[]
  let mut lineNo := 1
  for line in contents.splitOn "\n" do
    let name := line.trimAscii.toString
    if !name.isEmpty then
      out := out.push (lineNo, name)
    lineNo := lineNo + 1
  return out

/-- The cited names that `env` does not contain, with their line numbers. -/
def missingDecls (env : Environment) (decls : Array (Nat × String)) : Array (Nat × String) :=
  decls.filter fun (_, decl) => !env.contains decl.toName

def main (args : List String) : IO UInt32 := do
  let [pathStr] := args
    | IO.eprintln "usage: lake exe checkdecls blueprint/lean_decls"
      return 1
  let path : System.FilePath := pathStr
  unless ← path.pathExists do
    IO.eprintln s!"checkdecls: {path} does not exist; `leanblueprint web` writes it"
    return 1
  let decls := declLines (← IO.FS.readFile path)
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `NonmatricialTrace }, { module := `NonmatricialTrace.Solution }] {} (trustLevel := 1024) (level := .exported)
  let missing := missingDecls env decls
  if missing.isEmpty then
    IO.println s!"checkdecls: all {decls.size} declarations cited in {path} exist in the built libraries"
    return 0
  IO.eprintln
    s!"checkdecls: {missing.size} of the {decls.size} declarations cited in {path} are not in the built libraries:"
  for (lineNo, decl) in missing do
    IO.eprintln s!"  line {lineNo}: {decl}"
  return 1

end
