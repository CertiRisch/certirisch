import Risch.NLM.Defs

open Risch Risch.Build Risch.NLM
namespace Risch.NLM.Corpus

/-- R-exp-1226: `((exp(x) + (1)))*((exp(((1/2))*(log((x + exp(x))))))**(-1))` -/
def R_exp_1226 : Risch.Build.Expr := (.mul (.add (.exp .x) (.rat (1/1 : ℚ))) (.zpow (.exp (.mul (.rat (1/2 : ℚ)) (.log (.add .x (.exp .x))))) (-1)))

/-- R-exp-1243: `((exp(x))*((exp(((1/2))*(log((x + exp(x))))))**(-1)) + ((1))*((exp(((1/2))*(log((x + exp(x))))))**(-1)))` -/
def R_exp_1243 : Risch.Build.Expr := (.add (.mul (.exp .x) (.zpow (.exp (.mul (.rat (1/2 : ℚ)) (.log (.add .x (.exp .x))))) (-1))) (.mul (.rat (1/1 : ℚ)) (.zpow (.exp (.mul (.rat (1/2 : ℚ)) (.log (.add .x (.exp .x))))) (-1))))

/-- R-exp-1244: `(((x)*((exp(x) + (1))))*((exp(((1/2))*(log((x + exp(x))))))**(-1)) + ((2))*(exp(((1/2))*(log((x + exp(x)))))))` -/
def R_exp_1244 : Risch.Build.Expr := (.add (.mul (.mul .x (.add (.exp .x) (.rat (1/1 : ℚ)))) (.zpow (.exp (.mul (.rat (1/2 : ℚ)) (.log (.add .x (.exp .x))))) (-1))) (.mul (.rat (2/1 : ℚ)) (.exp (.mul (.rat (1/2 : ℚ)) (.log (.add .x (.exp .x)))))))

/-- R-exp-1245: `((((x)*(exp(x)))*((exp(((1/2))*(log((x + exp(x))))))**(-1)) + (x)*((exp(((1/2))*(log((x + exp(x))))))**(-1))) + ((2))*(exp(((1/2))*(log((x + exp(x)))))))` -/
def R_exp_1245 : Risch.Build.Expr := (.add (.add (.mul (.mul .x (.exp .x)) (.zpow (.exp (.mul (.rat (1/2 : ℚ)) (.log (.add .x (.exp .x))))) (-1))) (.mul .x (.zpow (.exp (.mul (.rat (1/2 : ℚ)) (.log (.add .x (.exp .x))))) (-1)))) (.mul (.rat (2/1 : ℚ)) (.exp (.mul (.rat (1/2 : ℚ)) (.log (.add .x (.exp .x)))))))

/-- R-exp-1246: `((x)*((exp(x) + (1))))*((exp(((1/2))*(log((x + exp(x))))))**(-1))` -/
def R_exp_1246 : Risch.Build.Expr := (.mul (.mul .x (.add (.exp .x) (.rat (1/1 : ℚ)))) (.zpow (.exp (.mul (.rat (1/2 : ℚ)) (.log (.add .x (.exp .x))))) (-1)))

/-- R-exp-1247: `(((x)*(exp(x)))*((exp(((1/2))*(log((x + exp(x))))))**(-1)) + (x)*((exp(((1/2))*(log((x + exp(x))))))**(-1)))` -/
def R_exp_1247 : Risch.Build.Expr := (.add (.mul (.mul .x (.exp .x)) (.zpow (.exp (.mul (.rat (1/2 : ℚ)) (.log (.add .x (.exp .x))))) (-1))) (.mul .x (.zpow (.exp (.mul (.rat (1/2 : ℚ)) (.log (.add .x (.exp .x))))) (-1))))

/-- R-exp-1248: `((x)*(exp(x)))*((exp(((1/2))*(log((x + exp(x))))))**(-1))` -/
def R_exp_1248 : Risch.Build.Expr := (.mul (.mul .x (.exp .x)) (.zpow (.exp (.mul (.rat (1/2 : ℚ)) (.log (.add .x (.exp .x))))) (-1)))

/-- R-exp-1250: `((((x)**(2))*((((3))*((x)**(2)) + ((5))*(exp(x)))))*((((5))*(exp(((1/2))*(log(((x)**(3) + ((5))*(exp(x))))))))**(-1)) + ((((4))*(x))*(exp(((1/2))*(log(((x)**(3) + ((5))*(exp(x))))))))*(((5))**(-1)))` -/
def R_exp_1250 : Risch.Build.Expr := (.add (.mul (.mul (.zpow .x (2)) (.add (.mul (.rat (3/1 : ℚ)) (.zpow .x (2))) (.mul (.rat (5/1 : ℚ)) (.exp .x)))) (.zpow (.mul (.rat (5/1 : ℚ)) (.exp (.mul (.rat (1/2 : ℚ)) (.log (.add (.zpow .x (3)) (.mul (.rat (5/1 : ℚ)) (.exp .x))))))) (-1))) (.mul (.mul (.mul (.rat (4/1 : ℚ)) .x) (.exp (.mul (.rat (1/2 : ℚ)) (.log (.add (.zpow .x (3)) (.mul (.rat (5/1 : ℚ)) (.exp .x))))))) (.zpow (.rat (5/1 : ℚ)) (-1))))

/-- R-exp-1251: `(((x)**(2))*(exp(x)))*((exp(((1/2))*(log(((x)**(3) + ((5))*(exp(x)))))))**(-1))` -/
def R_exp_1251 : Risch.Build.Expr := (.mul (.mul (.zpow .x (2)) (.exp .x)) (.zpow (.exp (.mul (.rat (1/2 : ℚ)) (.log (.add (.zpow .x (3)) (.mul (.rat (5/1 : ℚ)) (.exp .x)))))) (-1)))

/-- R-exp-1253: `(((-1) + ((-1))*(exp(x))))*((exp(((1/3))*(log((x + exp(x))))))**(-1))` -/
def R_exp_1253 : Risch.Build.Expr := (.mul (.add (.rat (-1/1 : ℚ)) (.mul (.rat (-1/1 : ℚ)) (.exp .x))) (.zpow (.exp (.mul (.rat (1/3 : ℚ)) (.log (.add .x (.exp .x))))) (-1)))

/-- R-exp-1254: `(((x)*((exp(((1/3))*(log((x + exp(x))))))**(-1)) + ((-1))*(exp(((2/3))*(log((x + exp(x))))))) + ((-1))*(((1))*((exp(((1/3))*(log((x + exp(x))))))**(-1))))` -/
def R_exp_1254 : Risch.Build.Expr := (.add (.add (.mul .x (.zpow (.exp (.mul (.rat (1/3 : ℚ)) (.log (.add .x (.exp .x))))) (-1))) (.mul (.rat (-1/1 : ℚ)) (.exp (.mul (.rat (2/3 : ℚ)) (.log (.add .x (.exp .x))))))) (.mul (.rat (-1/1 : ℚ)) (.mul (.rat (1/1 : ℚ)) (.zpow (.exp (.mul (.rat (1/3 : ℚ)) (.log (.add .x (.exp .x))))) (-1)))))

/-- R-exp-1255: `(x)*((exp(((1/3))*(log((x + exp(x))))))**(-1))` -/
def R_exp_1255 : Risch.Build.Expr := (.mul .x (.zpow (.exp (.mul (.rat (1/3 : ℚ)) (.log (.add .x (.exp .x))))) (-1)))

/-- R-exp-1257: `((((5))*(x) + ((((2))*(x) + (3)))*(exp(x))))*((exp(((1/3))*(log((x + exp(x))))))**(-1))` -/
def R_exp_1257 : Risch.Build.Expr := (.mul (.add (.mul (.rat (5/1 : ℚ)) .x) (.mul (.add (.mul (.rat (2/1 : ℚ)) .x) (.rat (3/1 : ℚ))) (.exp .x))) (.zpow (.exp (.mul (.rat (1/3 : ℚ)) (.log (.add .x (.exp .x))))) (-1)))

/-- R-exp-1258: `((((((2))*(x))*(exp(x)))*((exp(((1/3))*(log((x + exp(x))))))**(-1)) + (((2))*(x))*((exp(((1/3))*(log((x + exp(x))))))**(-1))) + ((3))*(exp(((2/3))*(log((x + exp(x)))))))` -/
def R_exp_1258 : Risch.Build.Expr := (.add (.add (.mul (.mul (.mul (.rat (2/1 : ℚ)) .x) (.exp .x)) (.zpow (.exp (.mul (.rat (1/3 : ℚ)) (.log (.add .x (.exp .x))))) (-1))) (.mul (.mul (.rat (2/1 : ℚ)) .x) (.zpow (.exp (.mul (.rat (1/3 : ℚ)) (.log (.add .x (.exp .x))))) (-1)))) (.mul (.rat (3/1 : ℚ)) (.exp (.mul (.rat (2/3 : ℚ)) (.log (.add .x (.exp .x)))))))

/-- R-exp-1266: `((x)**(2))*((exp(((1/2))*(log((x + exp(x))))))**(-1))` -/
def R_exp_1266 : Risch.Build.Expr := (.mul (.zpow .x (2)) (.zpow (.exp (.mul (.rat (1/2 : ℚ)) (.log (.add .x (.exp .x))))) (-1)))

/-- R-exp-1295: `(((((5))*((x)**(2)) + ((3))*(exp(((1/3))*(log((x + exp(x))))))) + ((((2))*((x)**(2)) + ((3))*(x)))*(exp(x))))*(((x)*(exp(((1/3))*(log((x + exp(x)))))))**(-1))` -/
def R_exp_1295 : Risch.Build.Expr := (.mul (.add (.add (.mul (.rat (5/1 : ℚ)) (.zpow .x (2))) (.mul (.rat (3/1 : ℚ)) (.exp (.mul (.rat (1/3 : ℚ)) (.log (.add .x (.exp .x))))))) (.mul (.add (.mul (.rat (2/1 : ℚ)) (.zpow .x (2))) (.mul (.rat (3/1 : ℚ)) .x)) (.exp .x))) (.zpow (.mul .x (.exp (.mul (.rat (1/3 : ℚ)) (.log (.add .x (.exp .x)))))) (-1)))

end Risch.NLM.Corpus

open Risch.NLM.Corpus
def wchk (e : Risch.Build.Expr) : String :=
  match runG0X e with
  | .integral _ _ _ _ w => if w = 0 then "integral w=0" else "integral WNONZERO"
  | r => r.verdict

#eval ("R_exp_1226", wchk R_exp_1226)
#eval ("R_exp_1243", wchk R_exp_1243)
#eval ("R_exp_1244", wchk R_exp_1244)
#eval ("R_exp_1245", wchk R_exp_1245)
#eval ("R_exp_1246", wchk R_exp_1246)
#eval ("R_exp_1247", wchk R_exp_1247)
#eval ("R_exp_1248", wchk R_exp_1248)
#eval ("R_exp_1250", wchk R_exp_1250)
#eval ("R_exp_1251", wchk R_exp_1251)
#eval ("R_exp_1253", wchk R_exp_1253)
#eval ("R_exp_1254", wchk R_exp_1254)
#eval ("R_exp_1255", wchk R_exp_1255)
#eval ("R_exp_1257", wchk R_exp_1257)
#eval ("R_exp_1258", wchk R_exp_1258)
#eval ("R_exp_1266", wchk R_exp_1266)
#eval ("R_exp_1295", wchk R_exp_1295)
