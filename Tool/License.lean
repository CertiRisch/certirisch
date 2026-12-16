/-!
# ADR 0070: `:license` (untrusted text)

What `:license` prints: CertiRisch's licence, the third-party software compiled into the program, and the logo's
provenance note (the README's licence section and the pre-release legal checklist, `notes/pre-release-plan.md`
§3). The full licence texts are in `THIRD_PARTY_NOTICES.txt`, shipped with every release (stage UP).
-/

namespace Risch.Tool.License

def text : String :=
  "CertiRisch is licensed under the Apache License 2.0: the LICENSE file in the release and at\n" ++
  "https://github.com/CertiRisch/certirisch.\n" ++
  "\n" ++
  "This program also contains, compiled in:\n" ++
  "  • the Lean 4 runtime, Batteries, Mathlib and CompPoly: Apache License 2.0;\n" ++
  "  • GMP: GNU Lesser General Public License v3, statically linked; THIRD_PARTY_NOTICES.txt says how to\n" ++
  "    relink it with another version of GMP;\n" ++
  "  • libuv: MIT License.\n" ++
  "The full licence texts are in THIRD_PARTY_NOTICES.txt, which comes with every release.\n" ++
  "\n" ++
  "The CertiRisch logo and avatar were made with an AI image generator (Google Gemini) and then cropped; they\n" ++
  "are not covered by the Apache License or any other licence. The CertiRisch name and logo identify this\n" ++
  "project; please don't use them in ways that suggest endorsement.\n"

end Risch.Tool.License
