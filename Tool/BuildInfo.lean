/-!
# ADR 0070 U2r: the build stamp (untrusted)

The committed file has development values. The release scripts (stage UP) regenerate it from `git describe`,
`git rev-parse --short HEAD`, the UTC date and `lake-manifest.json` before `lake build certirisch`
(ADR 0070 amendment 3, "Version line and coverage summary"). A release's version follows its tag (`v3.0` →
`3.0.0`); a development build shows the next planned release with `-dev` (`3.0.0-dev`; the lead, 2026-12-16).
-/

namespace Risch.Tool.BuildInfo

def version : String := "3.0.0-dev"
/-- The release tag (`none` in a development build). -/
def tag : Option String := none
def commit : String := "unstamped"
def date : String := "unstamped"
def mathlib : String := "v4.35.0"
def compPoly : String := "9be21b0"

def isDev : Bool := tag.isNone

end Risch.Tool.BuildInfo
