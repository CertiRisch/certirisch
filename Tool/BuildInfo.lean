/-!
# ADR 0070 U2r: the build stamp (untrusted)

The committed file has development values. The release scripts (stage UP) regenerate it from `git describe`,
`git rev-parse --short HEAD`, the UTC date and `lake-manifest.json` before `lake build certirisch`
(ADR 0070 amendment 3, "Version line and coverage summary"). A release's version follows its tag (`v3.0` →
`3.0.0`); a development build shows the next planned release with `-dev` (`3.0.0-dev`; the lead, 2026-12-16).

**Public previews** (ADR 0070 §28.6; the lead, 2026-12-19): before each push to the public repository, `version` is
set to `3.0.0-preview.N` (N counting the public pushes) in a small commit on `main`, with an entry in `CHANGELOG.md`.
SemVer orders `3.0.0-dev` < `3.0.0-preview.1` < `3.0.0-preview.2` < … < `3.0.0`.
-/

namespace Risch.Tool.BuildInfo

def version : String := "3.0.0-preview.4"
/-- The release tag (`none` in a development build). -/
def tag : Option String := none
def commit : String := "unstamped"
def date : String := "unstamped"
def mathlib : String := "v4.35.0"
def compPoly : String := "9be21b0"

def isDev : Bool := tag.isNone

/-- A public preview (`3.0.0-preview.N`): its stamp says "preview" rather than "development build". -/
def isPreview : Bool := (version.splitOn "-preview.").length == 2

end Risch.Tool.BuildInfo
