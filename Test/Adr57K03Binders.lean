import Risch.AlgC.M2.B2
import Risch.AlgC.M2.B3
import Risch.AlgC.M2.BCData
import Risch.AlgC.M2.BCMap
import Risch.AlgC.M2.Bases
import Risch.AlgC.M2.Bridges
import Risch.AlgC.M2.CertR
import Risch.AlgC.M2.CheckBC
import Risch.AlgC.M2.Defs
import Risch.AlgC.M2.Descent
import Risch.AlgC.M2.DivBC
import Risch.AlgC.M2.DivBCLin
import Risch.AlgC.M2.Eval
import Risch.AlgC.M2.ExpBC
import Risch.AlgC.M2.FibreW
import Risch.AlgC.M2.FinSupp
import Risch.AlgC.M2.Hensel
import Risch.AlgC.M2.Kummer
import Risch.AlgC.M2.LocalBC
import Risch.AlgC.M2.NonWeier
import Risch.AlgC.M2.Normal
import Risch.AlgC.M2.PlaceOver
import Risch.AlgC.M2.Points
import Risch.AlgC.M2.PointsW
import Risch.AlgC.M2.Prime
import Risch.AlgC.M2.Realiz
import Risch.AlgC.M2.Run
import Risch.AlgC.M2.RunA
import Risch.AlgC.M2.Scale
import Risch.AlgC.M2.ServicePrime
import Risch.AlgC.M2.TorA
import Risch.AlgC.M2.TorBK
import Risch.AlgC.M2.Under
import Risch.AlgC.M2.ValPow
import Risch.AlgC.M2.Wronskian
import Risch.AlgC.M2.RB.Answer
import Risch.AlgC.M2.RB.RatPart
import Risch.AlgC.M2.RB.Sanity
import Risch.AlgC.M2.RB.Avg
import Risch.AlgC.M2.RB.ResFactors
import Risch.AlgC.M2.RB.Psi
import Risch.AlgC.M2.RB.PsGen
import Risch.AlgC.M2.RB.NFEmb
import Risch.AlgC.M2.RB.PsiSem
import Risch.AlgC.M2.RB.PsiBlock
import Risch.AlgC.M2.RB.PsiTrace
import Risch.AlgC.M2.RB.PsiFactor
import Risch.AlgC.M2.RB.PsiRow
import Risch.AlgC.M2.RB.PsiRowQ
import Risch.AlgC.M2.RB.PsiSys
import Risch.AlgC.M2.RB.PsiSound
import Risch.AlgC.M2.RB.Galois
import Risch.AlgC.M2.RB.Recon
import Risch.AlgC.M2.RB.PsiOf
import Risch.AlgC.M2.RB.BoundNF
import Risch.AlgC.M2.RB.ChainDefs
import Risch.AlgC.M2.RB.ChainK
import Risch.AlgC.M2.RB.DescKCL
import Risch.AlgC.M2.RB.DescKConst
import Risch.AlgC.M2.RB.DescKEmb
import Risch.AlgC.M2.RB.DescKInf
import Risch.AlgC.M2.RB.DescKMain
import Risch.AlgC.M2.RB.DescKOver
import Risch.AlgC.M2.RB.FibreVSum
import Risch.AlgC.M2.RB.OrdK
import Risch.AlgC.M2.RB.OrdKComplete
import Risch.AlgC.M2.RB.OrdKFib
import Risch.AlgC.M2.RB.OrdKFrob
import Risch.AlgC.M2.RB.OrdKGeo
import Risch.AlgC.M2.RB.OrdKGeoC
import Risch.AlgC.M2.RB.OrdKGeoRed
import Risch.AlgC.M2.RB.OrdKMain
import Risch.AlgC.M2.RB.OrdKSound
import Risch.AlgC.M2.RB.OrdKThm
import Risch.AlgC.M2.RB.OrdKVal
import Risch.AlgC.M2.RB.PrimeRB
import Risch.AlgC.M2.RB.PrinKAux
import Risch.AlgC.M2.RB.PrinKBasis
import Risch.AlgC.M2.RB.PrinKDefs
import Risch.AlgC.M2.RB.PrinKGen
import Risch.AlgC.M2.RB.PrinKInfVal
import Risch.AlgC.M2.RB.PrinKInv
import Risch.AlgC.M2.RB.PrinKLin
import Risch.AlgC.M2.RB.PrinKOrd
import Risch.AlgC.M2.RB.PrinKReadFin
import Risch.AlgC.M2.RB.PrinKReadInf
import Risch.AlgC.M2.RB.PrinKRep
import Risch.AlgC.M2.RB.PrinKSound
import Risch.AlgC.M2.RB.PrinKSpec
import Risch.AlgC.M2.RB.ResDivK
import Risch.AlgC.M2.RB.ResDivKAvg
import Risch.AlgC.M2.RB.ResDivKBasic
import Risch.AlgC.M2.RB.ResDivKDeg
import Risch.AlgC.M2.RB.ResDivKFib
import Risch.AlgC.M2.RB.ResDivKPt
import Risch.AlgC.M2.RB.ResDivKRes
import Risch.AlgC.M2.RB.ResDivKSep
import Risch.AlgC.M2.RB.ResDivKSpec
import Risch.AlgC.M2.RB.ResDivKSupp
import Risch.AlgC.M2.RB.ResDivKSuppOk
import Risch.AlgC.M2.RB.ResDivKTrace
import Risch.AlgC.M2.RB.ResListedK
import Risch.AlgC.M2.RB.ResRoot
import Risch.AlgC.M2.RB.SupportNKBasic
import Risch.AlgC.M2.RB.SupportNKDefs
import Risch.AlgC.M2.RB.SupportNKPrec
import Risch.AlgC.M2.RB.SupportNKShape
import Risch.AlgC.M2.RB.SupportNKSpec
import Risch.AlgC.M2.RB.TorsionK
import Risch.AlgC.M2.RB.TragerSpan
import Risch.G5.K.CompMults
import Risch.G5.K.CompleteDefs
import Risch.G5.K.CompleteBasic
import Risch.G5.K.RedInt
import Risch.G5.K.RedGood2
import Risch.G5.K.CompRep
import Risch.G5.K.CompExtRep
import Risch.G5.K.PlaceWit
import Risch.G5.K.RedSpecBI
import Risch.G5.K.RedSpec
import Risch.G5.K.RedOverPl2
import Risch.G5.K.CompPlace
import Risch.G5.K.RedPrim
import Risch.G5.K.PlaceWitDisc
import Risch.G5.K.RedPrincipal2
import Risch.G5.K.RiemRank
import Risch.G5.K.RiemTaylor
import Risch.G5.K.RedCard
import Risch.G5.K.RedDeg
import Risch.G5.K.RiemTorsRed
import Risch.G5.K.CompDeg
import Risch.G5.K.CompRed
import Risch.G5.K.RiemDAp
import Risch.G5.K.CompCert
import Risch.G5.K.CompMath
import Risch.G5.K.CompCertK
import Risch.G5.K.WFibre
import Risch.G5.K.WFibre2
import Risch.G5.K.WAssembly
import Risch.G5.K.BaseDisc
import Risch.G5.K.BasePt
import Risch.G5.K.Branch
import Risch.G5.K.Defs
import Risch.G5.K.Det
import Risch.G5.K.DiscFactor
import Risch.G5.K.DiscPlace
import Risch.G5.K.DiscRoots
import Risch.G5.K.DiscUnique
import Risch.G5.K.DivSheet
import Risch.G5.K.Gauss
import Risch.G5.K.GoodPrime
import Risch.G5.K.InfBound
import Risch.G5.K.IntBasis
import Risch.G5.K.Internal
import Risch.G5.K.Kprime5
import Risch.G5.K.LemmaS5
import Risch.G5.K.LiftDiv
import Risch.G5.K.NilDisc
import Risch.G5.K.OCEquiv
import Risch.G5.K.OrderBranch
import Risch.G5.K.OtherSheets
import Risch.G5.K.Points
import Risch.G5.K.PolySmall
import Risch.G5.K.PowSer
import Risch.G5.K.PsiReg
import Risch.G5.K.PsiVal
import Risch.G5.K.RankLeftInv
import Risch.G5.K.RedBasic
import Risch.G5.K.RedBridge
import Risch.G5.K.RedCoords
import Risch.G5.K.RedDS2
import Risch.G5.K.RedDefs
import Risch.G5.K.RedGood
import Risch.G5.K.RedInfVal
import Risch.G5.K.RedOverPl
import Risch.G5.K.RedPrincipal
import Risch.G5.K.ResStep
import Risch.G5.K.RiemPlace
import Risch.G5.K.RiemReduced
import Risch.G5.K.RouteBDefs
import Risch.G5.K.Run
import Risch.G5.K.S0Small
import Risch.G5.K.S1Deg
import Risch.G5.K.S1Prep
import Risch.G5.K.S5Coords
import Risch.G5.K.S5Disc
import Risch.G5.K.S5Prep
import Risch.G5.K.S5Psi
import Risch.G5.K.ServiceQ
import Risch.G5.K.SheetHom
import Risch.G5.K.SheetInt
import Risch.G5.K.SheetZero
import Risch.G5.K.SheetZero2
import Risch.G5.K.SheetZeroDiv
import Risch.G5.K.ShiftSmall
import Risch.G5.K.Sister
import Risch.G5.K.Sound
import Risch.G5.K.TaylorPrefix
import Risch.G5.K.TaylorRowSpec
import Risch.G5.K.Unram
import Risch.G5.K.ValPi
import Risch.G5.K.XMults
import Risch.G5.DistCombine
import Risch.G5.DistProd
import Risch.G5.DivSheet
import Risch.G5.EvQ
import Risch.G5.HoloCount
import Risch.G5.NormWdiv
import Risch.G5.PSInt
import Risch.G5.PolySmall
import Risch.G5.RedBridge
import Risch.G5.RedCompare
import Risch.G5.RedCoords
import Risch.G5.RedDisc
import Risch.G5.RedFibre
import Risch.G5.RedGood
import Risch.G5.RedInfDeg
import Risch.G5.RedMul
import Risch.G5.RedNorm
import Risch.G5.RedNormNe
import Risch.G5.RedSpec
import Risch.G5.RiemAux
import Risch.G5.RiemClass
import Risch.G5.RiemCond
import Risch.G5.RiemCore
import Risch.G5.RiemDefs
import Risch.G5.RiemMap
import Risch.G5.RiemTors
import Risch.G5.RiemTorsAux
import Risch.G5.RiemWeight
import Risch.G5.RootSep
import Risch.G5.S5Prep
import Risch.G5.SheetInt
import Risch.G5.SheetSep
import Risch.G5.SheetZero
import Risch.G5.Sheets
import Risch.G5.ShiftSmall
import Risch.G5.DiscKernel
import Risch.G5.DiscData
import Risch.G5.RiemReduced
import Risch.G5.ResStep
import Risch.G5.PowSer
import Risch.G5.S1Prep
import Risch.G5.RankLeftInv
import Risch.G5.S0Small
import Risch.G5.Kprime5
import Risch.AlgC.M2.RB.BCK
import Risch.AlgC.M2.RB.Compositum
import Risch.AlgC.M2.RB.DescentK
import Risch.AlgC.M2.RB.DivBCK
import Risch.AlgC.M2.RB.EvalBridge
import Risch.AlgC.M2.RB.LinkK
import Risch.AlgC.M2.RB.LogBlocks
import Risch.AlgC.M2.RB.LogDefs
import Risch.AlgC.M2.RB.PlaceOverK
import Risch.AlgC.M2.RB.PrimeRBA
import Risch.AlgC.M2.RB.PrimeRBS
import Risch.AlgC.M2.RB.RBFactor
import Risch.AlgC.M2.RB.RBIntegral
import Risch.AlgC.M2.RB.RBNotElem
import Risch.AlgC.M2.RB.RBNotElemA
import Risch.AlgC.M2.RB.RBNotElemAux
import Risch.AlgC.M2.RB.RBNotElemAux2
import Risch.AlgC.M2.RB.RBNotElemFinal
import Risch.AlgC.M2.RB.RBOut
import Risch.AlgC.M2.RB.RBTotal
import Risch.AlgC.M2.RB.RatBranch
import Risch.AlgC.M2.RB.RatS1
import Risch.AlgC.M2.RB.RatTail
import Risch.AlgC.M2.RB.RatUpper
import Risch.AlgC.M2.RB.RedEqK
import Risch.AlgC.M2.RB.RedRed
import Risch.AlgC.M2.RB.RemBlocks
import Risch.AlgC.M2.RB.RemDefs
import Risch.AlgC.M2.RB.RemEval
import Risch.AlgC.M2.RB.RemNorm
import Risch.AlgC.M2.RB.RemReduce
import Risch.AlgC.M2.RB.RemTail
import Risch.AlgC.M2.RB.RemTailNE
import Risch.AlgC.M2.RB.RemTerm
import Risch.AlgC.M2.RB.Run2
import Risch.AlgC.M2.RB.Run2Eq
import Risch.AlgC.M2.RB.Run2Sound
import Risch.AlgC.M2.RB.Run2Total
import Risch.AlgC.M2.RB.Solve2Sound
import Risch.AlgC.M2.RB.SupportNKMono
import Risch.AlgC.M2.RB.TdsComp
import Risch.AlgC.M3.Bodies
import Risch.AlgC.M3.Holo
import Risch.AlgC.M3.NonWeier3
import Risch.AlgC.M3.Norm
import Risch.AlgC.M3.Prime3
import Risch.AlgC.M3.PrimeB3
import Risch.AlgC.M3.PrimeRB3
import Risch.AlgC.M3.PrimeRBS3
import Risch.AlgC.M3.PrinOf3
import Risch.AlgC.M3.Real
import Risch.AlgC.M3.Scope
import Risch.AlgC.M3.TdsComp3
import Risch.AlgC.M3.FibreInf3
import Risch.AlgC.M3.FibreInf3Arith
import Risch.AlgC.M3.FibreInf3Place
import Risch.AlgC.M3.FibreInf3Proof
import Risch.AlgC.M3.CharpolyU3
import Risch.AlgC.M3.InfDefs
import Risch.AlgC.M3.K1Texts3
import Risch.AlgC.M3.PlaceInf3
import Risch.AlgC.M3.RInfSpec3
import Risch.AlgC.M3.ResInf3
import Risch.AlgC.M3.ResInfAt3
import Risch.AlgC.M3.ResInfEm3
import Risch.AlgC.M3.ResInfQ
import Risch.AlgC.M3.ResInfSer
import Risch.AlgC.M3.ResRational3
import Risch.AlgC.M3.ResRoot3
import Risch.AlgC.M3.ResZero3
import Risch.AlgC.M3.Fibre3
import Risch.AlgC.M3.ResDivDefs3
import Risch.AlgC.M3.ResDivSupp3
import Risch.AlgC.M3.ResInfRead3
import Risch.AlgC.M3.ResDivInfAlg3
import Risch.AlgC.M3.ResDivInfPl3
import Risch.AlgC.M3.ResDivInfRes3
import Risch.AlgC.M3.ResDivAll3
import Risch.AlgC.M3.ResDivDeg3
import Risch.AlgC.M3.ResDivSpec3
import Risch.AlgC.M3.Torsion3
import Risch.AlgC.M3.SupportNK3
import Risch.AlgC.M3.LogBlocks3
import Risch.AlgC.M3.AtInfK3
import Risch.AlgC.M3.BaseChange3
import Risch.AlgC.M3.BridgeExists3
import Risch.AlgC.M3.BridgeId3
import Risch.AlgC.M3.BridgeInf3
import Risch.AlgC.M3.BridgeQ3
import Risch.AlgC.M3.BridgeTexts3
import Risch.AlgC.M3.DS1Aff3
import Risch.AlgC.M3.DS1Inf3
import Risch.AlgC.M3.DS1Main3
import Risch.AlgC.M3.DescQ3
import Risch.AlgC.M3.Holo3
import Risch.AlgC.M3.InfBC3
import Risch.AlgC.M3.InfCount3
import Risch.AlgC.M3.InfDatum
import Risch.AlgC.M3.InfNormal3
import Risch.AlgC.M3.InfWdeg3
import Risch.AlgC.M3.LiftDiv3
import Risch.AlgC.M3.NonTors3a
import Risch.AlgC.M3.NonTors3b
import Risch.AlgC.M3.NonTorsTexts3
import Risch.AlgC.M3.PNorm3
import Risch.AlgC.M3.PrinDesc3
import Risch.AlgC.M3.RedCompat3
import Risch.AlgC.M3.RedDeg3
import Risch.AlgC.M3.RedDegQ3
import Risch.AlgC.M3.RedEqK3
import Risch.AlgC.M3.RedModel3
import Risch.AlgC.M3.RedPrin3
import Risch.AlgC.M3.RedPrinK3
import Risch.AlgC.M3.RedPrinTexts3
import Risch.AlgC.M3.Reduced3
import Risch.AlgC.M3.ReducedK3
import Risch.AlgC.M3.RiemCore3
import Risch.AlgC.M3.RiemDA3
import Risch.AlgC.M3.RiemFrob3
import Risch.AlgC.M3.RiemInf3
import Risch.AlgC.M3.Sanity3
import Risch.AlgC.M3.SanityGcd3
import Risch.AlgC.M3.SanityInf3
import Risch.AlgC.M3.Spec3
import Risch.AlgC.M3.SumInf3
import Risch.AlgC.M3.ThetaEq3
import Risch.AlgC.M3.TorK3a
import Risch.AlgC.M3.TorK3b
import Risch.AlgC.M3.TorTexts3
import Risch.AlgC.M3.AuxBranch3
import Risch.AlgC.M3.InfCondSpec3
import Risch.AlgC.M3.InfMatch3
import Risch.AlgC.M3.InfMatchRed3
import Risch.AlgC.M3.InfRed3
import Risch.AlgC.M3.InfRows3
import Risch.AlgC.M3.InfSep3
import Risch.AlgC.M3.LenInf3
import Risch.AlgC.M3.OrdAux3
import Risch.AlgC.M3.OrdFib3
import Risch.AlgC.M3.OrdGeo3
import Risch.AlgC.M3.OrdInf3
import Risch.AlgC.M3.OrdInfExact3
import Risch.AlgC.M3.OrdSound3
import Risch.AlgC.M3.OrdTexts3
import Risch.AlgC.M3.OrdVal3
import Risch.AlgC.M3.PiecesConv3
import Risch.AlgC.M3.PrinCleared3
import Risch.AlgC.M3.PrinGe3
import Risch.AlgC.M3.PrinHlen3
import Risch.AlgC.M3.PrinInf3
import Risch.AlgC.M3.PrinK3Aux
import Risch.AlgC.M3.PrinKGen3
import Risch.AlgC.M3.PrinKMat3
import Risch.AlgC.M3.PrinKSpec3
import Risch.AlgC.M3.PrinKTexts3
import Risch.AlgC.M3.PrinOfQ3
import Risch.AlgC.M3.OrdBound3
import Risch.AlgC.M3.OrdFrobK3
import Risch.AlgC.M3.OrdGeoC3
import Risch.AlgC.M3.OrdInfC3
import Risch.AlgC.M3.OrdComplete3
import Risch.AlgC.M3.RebuildInf3
import Risch.AlgC.M3.GCertG1
import Risch.AlgC.M3.GCertG1Sem
import Risch.AlgC.M3.GCertG1Alg
import Risch.AlgC.M3.GCertG1Inv
import Risch.AlgC.M3.GCertG1Read
import Risch.AlgC.M3.GCertG1Prog
import Risch.AlgC.M3.GCertG1Exit
import Risch.AlgC.M3.GCertG1DInf
import Risch.AlgC.M3.GCertG1Bound
import Risch.AlgC.M3.B2Inf3
import Risch.AlgC.M3.TorA3
import Risch.AlgC.M3.P1Bound3
import Risch.AlgC.M3.OrdInfSome3
import Risch.AlgC.M3.PrecS3
import Risch.AlgC.M3.LenInf3Split
import Risch.AlgC.M3.K1Texts
import Risch.AlgC.M3.TragerSuper3
import Risch.AlgC.M3.PrimeQ3
import Risch.AlgC.M3.RunK1
import Risch.AlgC.M3.GCertS3
import Risch.AlgC.M3.PathZero3
import Risch.AlgC.M3.PathRat3
import Risch.AlgC.M3.UpperRat3
import Risch.AlgC.M3.PathRBOut3
import Risch.AlgC.M3.PathRBTot3
import Risch.AlgC.M3.PathRBInt3
import Risch.AlgC.M3.PathRBNE3
import Risch.AlgC.M3.PathRBLink3
import Risch.AlgC.M3.PathRBNEA3
import Risch.AlgC.M3.PathRBFinal3
import Risch.AlgC.M3.CompleteM3
import Risch.AlgC.M4.B1
import Risch.AlgC.M4.B2
import Risch.AlgC.M4.B5
import Risch.AlgC.M4.C2
import Risch.AlgC.M4.P2.Norm
import Risch.AlgC.M4.P2.CheckI
import Risch.AlgC.M4.P2.Taylor
import Risch.AlgC.M4.P2.Bridge
import Risch.AlgC.M4.P2.Base
import Risch.AlgC.M4.P2.Check
import Risch.AlgC.M4.P2.Sound
import Risch.AlgC.M4.P3.H3
import Risch.AlgC.M4.P3.H3Q
import Risch.AlgC.M4.P3.H1
import Risch.AlgC.M4.P3.DerivP
import Risch.AlgC.M4.P3.HermP
import Risch.AlgC.M4.P3.HermProof
import Risch.AlgC.M4.P4.Irr
import Risch.AlgC.M4.P4.Branch
import Risch.AlgC.M4.P4.BranchInf
import Risch.AlgC.M4.P4.ResFin
import Risch.AlgC.M4.P4.ResInf
import Risch.AlgC.M4.P4.InfSer
import Risch.AlgC.M4.P4.ResPoly
import Risch.AlgC.M4.P4.Bridge
import Risch.AlgC.M4.P4.S1
import Risch.AlgC.M4.P4.S23
import Risch.AlgC.M4.P5.Coord
import Risch.AlgC.M4.P5.Orders
import Risch.AlgC.M4.P5.Inf
import Risch.AlgC.M4.P5.Anti
import Risch.AlgC.M4.P5.Lin
import Risch.AlgC.M4.P5.LinIff
import Risch.AlgC.M4.P5.Run
import Risch.GC.DetGE
import Risch.AlgC.M4.P6.Branch
import Risch.AlgC.M4.P6.Ord
import Risch.AlgC.M4.P6.Inf
import Risch.AlgC.M4.P6.Model
import Risch.AlgC.M4.P6.RiemAff
import Risch.AlgC.M4.P6.RiemIdx
import Risch.AlgC.M4.P6.RiemHelp
import Risch.AlgC.M4.P6.RiemConj
import Risch.AlgC.M4.P6.Riemann
import Risch.AlgC.M4.P6.ResField
import Risch.AlgC.M4.P6.Ram
import Risch.AlgC.M4.P6.RamOrd
import Risch.AlgC.M4.P6.RamWit
import Risch.AlgC.M4.P6.RamPlace
import Risch.AlgC.M4.P6.UnramPlace
import Risch.AlgC.M4.P6.RamCheck
import Risch.AlgC.M4.P6.TopSep
import Risch.AlgC.M4.P6.Basis
import Risch.AlgC.M4.P6.Fibre
import Risch.AlgC.M4.P6.AtInf
import Risch.AlgC.M4.P6.SpecP
import Risch.AlgC.M4.P6.OrdRows
import Risch.AlgC.M4.P6.OrdRowsSpec
import Risch.AlgC.M4.P6.OrdRowsHensel
import Risch.AlgC.M4.P6.OrdRowsLocal
import Risch.AlgC.M4.P6.OrdRowsConv
import Risch.AlgC.M4.P6.OrdRowsPt
import Risch.AlgC.M4.P6.Tube
import Risch.AlgC.M4.P6.FibreSum
import Risch.AlgC.M4.P6.InfSum
import Risch.AlgC.M4.P6.DegZero
import Risch.AlgC.M4.P6.OrdInfRows
import Risch.AlgC.M4.P6.UnkBound
import Risch.AlgC.M4.P6.PrinP
import Risch.AlgC.M4.P6.RedModelP
import Risch.AlgC.M4.P6.RedCompatP
import Risch.AlgC.M4.P6.PointsP
import Risch.AlgC.M4.P6.WitPts
import Risch.AlgC.M4.P6.InfLink
import Risch.AlgC.M4.P6.ELink
import Risch.AlgC.M4.P6.RedInj
import Risch.AlgC.M4.P6.RedDivP
import Risch.AlgC.M4.P6.RedDivInfP
import Risch.AlgC.M4.P6.RedDegP
import Risch.AlgC.M4.P6.RedFrobP
import Risch.AlgC.M4.P6.OrdRedP
import Risch.AlgC.M4.P6.PtPlaceP
import Risch.AlgC.M4.P6.RedRowsP
import Risch.AlgC.M4.P6.RedClassP
import Risch.AlgC.M4.P6.OrdSoundP
import Risch.AlgC.M4.P6.OrdSoundP2
import Risch.AlgC.M4.P6.OrdSoundMainP
import Risch.AlgC.M4.P6.RedHyp
import Risch.AlgC.M4.P6.DvdP
import Risch.AlgC.M4.P6.MusepP
import Risch.AlgC.M4.P6.ResAlgP
import Risch.AlgC.M4.P6.CompHelpP
import Risch.AlgC.M4.P6.OrdCompP
import Risch.AlgC.M4.P6.OrdCompP2
import Risch.AlgC.M4.P6.OrdCompMainP
import Risch.AlgC.M4.P6.OrdMul
import Risch.AlgC.M4.P6.ResNZ
import Risch.AlgC.M4.P6.PrinSub
import Risch.AlgC.M4.P6.FrobP
import Risch.AlgC.M4.P6.ClearP
import Risch.AlgC.M4.P6.CodesP
import Risch.AlgC.M4.P6.TorsP
import Risch.AlgC.M4.P6.BranchH
import Risch.AlgC.M4.P6.PlaceMainP
import Risch.AlgC.M4.P6.PlaceCheckP
import Risch.AlgC.M4.P6.PlaceProdP
import Risch.AlgC.M4.P6.PrinOfP
import Risch.AlgC.M4.P6.PrinLinP
import Risch.AlgC.M4.P6.PrinInfP
import Risch.AlgC.M4.P6.PrinRepP
import Risch.AlgC.M4.P6.PrinGenP
import Risch.AlgC.M4.P6.PrinSpecP
import Risch.AlgC.M4.P6.SupportP
import Risch.AlgC.M4.P6.FibQAuxP
import Risch.AlgC.M4.P6.FibQPlaceP
import Risch.AlgC.M4.P6.FibQFibreP
import Risch.AlgC.M4.P6.FibNFPlaceP
import Risch.AlgC.M4.P6.SuppFactsP
import Risch.AlgC.M4.P7.Wronski
import Risch.AlgC.M4.P7.WronskiTaylor
import Risch.AlgC.M4.P7.WronskiRes
import Risch.AlgC.M4.P7.WronskiExists
import Risch.AlgC.M4.P7.EulerP
import Risch.AlgC.M4.P7.EulerBranch
import Risch.AlgC.M4.P7.EqDAPa
import Risch.AlgC.M4.P7.EqDAP
import Risch.AlgC.M4.P7.TaylorRedP
import Risch.AlgC.M4.P7.LiftP
import Risch.AlgC.M4.P7.LiftInfP
import Risch.AlgC.M4.P7.LiftDivP
import Risch.AlgC.M4.P7.LiftDegP
import Risch.AlgC.M4.P7.LiftRatP
import Risch.AlgC.M4.P7.LiftRiemP
import Risch.AlgC.M4.P7.LiftTransP
import Risch.AlgC.M4.P7.LiftPoleP
import Risch.AlgC.M4.P7.LiftMemP
import Risch.AlgC.M4.P7.LiftLSpaceP
import Risch.AlgC.M4.P7.ReducedP
import Risch.AlgC.M4.P7.SpecBrP
import Risch.AlgC.M4.P7.SpecSumP
import Risch.AlgC.M4.P7.SpecCentreP
import Risch.AlgC.M4.P7.ParIndepP
import Risch.AlgC.M4.P7.SwapP
import Risch.AlgC.M4.P7.SpecAffP
import Risch.AlgC.M4.P7.InfChartP
import Risch.AlgC.M4.P7.InfOrdP
import Risch.AlgC.M4.P7.InfSpecP
import Risch.AlgC.M4.P7.SpecGlobP
import Risch.AlgC.M4.P7.RedPrinP
import Risch.AlgC.M4.P7.GoodSmP
import Risch.AlgC.M4.P7.CheckIP
import Risch.AlgC.M4.P7.TorsAuxP
import Risch.AlgC.M4.P7.TorsionP
import Risch.AlgC.M4.P7.SmoothCertP
import Risch.AlgC.M4.P7.PrimeAuxP
import Risch.AlgC.M4.P7.PrimeTestsP
import Risch.AlgC.M4.P7.PrimeP
import Risch.AlgC.M4.P7.WitKP
import Risch.AlgC.M4.P7.PrimeCofP
import Risch.AlgC.M4.P7.BaseChP
import Risch.AlgC.M4.P7.TorsExtP
import Risch.AlgC.M4.P7.PrimeExtP
import Risch.AlgC.M4.P7.BasePtP
import Risch.AlgC.M4.P7.ResDivP
import Risch.AlgC.M4.P7.CenterP
import Risch.AlgC.M4.P7.ResFinP
import Risch.AlgC.M4.P7.ResDivFinThm
import Risch.AlgC.M4.P7.ResDivInfThm
import Risch.AlgC.M4.P7.PrecNP
import Risch.AlgC.M4.P7.DescP
import Risch.AlgC.M4.P7.CoordP
import Risch.AlgC.M4.P7.DescCoreP
import Risch.AlgC.M4.P7.RemP
import Risch.AlgC.M4.P7.TragerP
import Risch.AlgC.M4.P7.RunP
import Risch.AlgC.M4.P7.RunSpecP
import Risch.AlgC.M4.P7.SupportPrecP
import Risch.AlgC.M4.P7.RatTailP
import Risch.AlgC.M4.P7.RatBranchSound
import Risch.AlgC.M4.P7.RunM41
import Risch.AlgC.M4.P7.CompleteM41
import Risch.AlgC.M4.P8.BasesK
import Risch.AlgC.M4.P8.LocalP
import Risch.AlgC.M4.P8.B2P
import Risch.AlgC.M4.P8.SepP
import Risch.AlgC.M4.P8.SupportPK
import Risch.AlgC.M4.P8.ResDivPK
import Risch.AlgC.M4.P8.ResReadP
import Risch.AlgC.M4.P8.ResReadPK
import Risch.AlgC.M4.P8.ResDivPKStruct
import Risch.AlgC.M4.P8.ResDivPKEntry
import Risch.AlgC.M4.P8.ResAtBC
import Risch.AlgC.M4.P8.ResResFinPK
import Risch.AlgC.M4.P8.ResResInfPK
import Risch.AlgC.M4.P8.ResDivPKSpec
import Risch.AlgC.M4.P8.PrecNPK
import Risch.AlgC.M4.P8.TaylorMapP
import Risch.AlgC.M4.P8.PrimeRBP
import Risch.AlgC.M4.P8.CompositumP
import Risch.AlgC.M4.P8.TorsExtPK
import Risch.AlgC.M4.P8.PrimeRBPSpec
import Risch.AlgC.M4.P8.DescEmbKP
import Risch.AlgC.M4.P8.ConstP
import Risch.AlgC.M4.P8.DescKP
import Risch.AlgC.M4.P8.TorsionPK
import Risch.AlgC.M4.P8.RemBlocksP
import Risch.AlgC.M4.P8.RbBranchP
import Risch.AlgC.M4.P8.RemValP
import Risch.AlgC.M4.P8.RemBlocksValP
import Risch.AlgC.M4.P8.RbBranchTotP
import Risch.AlgC.M4.P8.SupportPKPrec
import Risch.AlgC.M4.P8.RbOutP
import Risch.AlgC.M4.P8.RbNotPrinP
import Risch.AlgC.M4.P8.LogBlocksP
import Risch.AlgC.M4.P8.RbHuP
import Risch.AlgC.M4.P8.RbBranchSoundP
import Risch.AlgC.M4.P8.CompleteM4
import Risch.AlgC.M4.P6.FibNFFibreP
import Risch.AlgC.M4.P6.ResNFP
import Risch.AlgC.M4.P6.SuppAuxP
import Risch.AlgC.M4.P6.PrinKerP
import Risch.AlgC.M4.P6.InfBoundP
import Risch.AlgC.M4.BranchA
import Risch.AlgC.M4.Bridge4
import Risch.AlgC.M4.Chart
import Risch.AlgC.M4.ClassPB
import Risch.AlgC.M4.ClassPBCore
import Risch.AlgC.M4.ClassPBRows
import Risch.AlgC.M4.FactorLift
import Risch.AlgC.M4.GoodRed
import Risch.AlgC.M4.Hensel
import Risch.AlgC.M4.HenselZpT
import Risch.AlgC.M4.InfDeg
import Risch.AlgC.M4.L6
import Risch.AlgC.M4.L6Defs
import Risch.AlgC.M4.Lemma34
import Risch.AlgC.M4.LocalDVR
import Risch.AlgC.M4.LocalFactor
import Risch.AlgC.M4.Normality
import Risch.AlgC.M4.PKSteps
import Risch.AlgC.M4.ParAt
import Risch.AlgC.M4.PointCount
import Risch.AlgC.M4.PointPlace
import Risch.AlgC.M4.RationalPt
import Risch.AlgC.M4.Recentre
import Risch.AlgC.M4.ReducedTube
import Risch.AlgC.M4.SmoothCpProof
import Risch.AlgC.M4.SmoothIrr
import Risch.AlgC.M4.Step1
import Risch.AlgC.M4.Step234a
import Risch.AlgC.M4.Step234b
import Risch.AlgC.M4.Step234c
import Risch.AlgC.M4.Step234d
import Risch.AlgC.M4.Step234e
import Risch.AlgC.M4.Step56a
import Risch.AlgC.M4.Step56b
import Risch.AlgC.M4.Step56c
import Risch.AlgC.M4.Step56d
import Risch.AlgC.M4.Step56e
import Risch.AlgC.M4.Step56f
import Risch.AlgC.M4.Step56g
import Risch.AlgC.M4.Step56h
import Risch.AlgC.M4.Step56i
import Risch.AlgC.M4.Top
import Risch.AlgC.M4.TopDefs
import Risch.AlgC.M4.TubeAlg
import Risch.AlgC.M4.TubeCount
import Risch.AlgC.M4.TubeFactor
import Risch.AlgC.M4.TubeNorm
import Risch.AlgC.M4.Weierstrass
-- Narrowed (lead, 2026-11-25): every K0-3 module (Risch/G5/K/), and the modules of the reused ℚ
-- declarations (the reuse list below); not `import Risch`.

/-!
# ADR 0057 amendment D (K0-3): the binder scan and the reuse scan, pinned

Two checks on K0-3's build (steps 1–4), in their permanent form (the lead, 2026-11-25, before gating
steps 1–4; the scratch forms were `Scan3`/`B4Scan3.lean` and `ratscan*.lean`).

**Binder scan (trigger T8).** Every theorem in a `Risch.G5.K.*` module whose statement binds, at any
depth, a `RingHom`, `RingEquiv`, `AlgHom`, `AlgEquiv` or `Algebra` instance must be listed below
with its D-4 class (σ = σ (kind 1) as widened, A, B, E, O). A theorem not listed is a binder the
classification has not seen: T8, stop for the lead. A listed theorem no longer found fails too (the
list stays exact). Auto-generated names (`_proof_N`, `_simp_N`, `eq_N`, `congr_simp`, `mk.inj`,
`mk.injEq`, `mk.sizeOf_spec`) are accepted when the declaration they belong to is a definition or
structure (its equation or constructor lemmas), or a listed theorem (its proof's auxiliary lemmas).
A listed theorem whose only map binders are in its auto-generated lemmas counts as found (amendment,
lead 2026-12-03, ADR 0060 S3).

**Reuse scan.** The ℚ declarations K0-3 reuses unchanged (steps 1–4; build notes) must not mention
`Rat`, a `Risch.GC` declaration outside `Risch.GC.K`, or a `Risch.G5` declaration whose name ends
in `5` (G5's ℚ-only executable layer) in their types: the scratch scans' predicate.

Negative controls: `scripts/test_adr57k03_scans.py` (a planted unlisted binder theorem, a listed row
removed, two ℚ lemmas added to the reuse list).
-/

open Lean Meta Elab Command

namespace Adr57K03Binders

/-- The controls set this to `true` to scan this file's own theorems as well. -/
def scanThisFile : Bool := false

def autoComp (s : String) : Bool :=
  s.startsWith "_proof_" || s.startsWith "_simp_" || s == "congr_simp" || s == "sizeOf_spec" ||
  s == "inj" || s == "injEq" || (s.startsWith "eq_" && s.length > 3 && (s.drop 3).all Char.isDigit)

/-- The declaration an auto-generated name belongs to; `none` if the name is not auto-generated. -/
def autoRoot (n : Name) : Option Name := Id.run do
  let cs := n.components
  for i in [0:cs.length] do
    let s := cs[i]!.toString
    if autoComp s then
      let j := if (s == "inj" || s == "injEq" || s == "sizeOf_spec") && i > 0 &&
        cs[i-1]!.toString == "mk" then i - 1 else i
      return some (cs.take j |>.foldl (fun acc c => acc ++ c) Name.anonymous)
  return none

def mapHead (t : Expr) : Bool :=
  match t.getAppFn.constName? with
  | some ``RingHom | some ``RingEquiv | some ``AlgHom | some ``AlgEquiv | some ``Algebra => true
  | _ => false

partial def hasMapBinder (e : Expr) : Bool :=
  match e with
  | .forallE _ t b _ | .lam _ t b _ => mapHead t || hasMapBinder t || hasMapBinder b
  | .app f a => hasMapBinder f || hasMapBinder a
  | .mdata _ b => hasMapBinder b
  | .letE _ t v b _ => hasMapBinder t || hasMapBinder v || hasMapBinder b
  | _ => false

/-- The binder theorems, with their D-4 class (build notes, class σ table; D-4's A, B, E, O). -/
def expectedBinders : List (Name × String) := [
  -- ADR 0062 milestone 4 (Risch/AlgC/M4/; 2026-12-09): classes signed off by the lead by group, 2026-12-09 (σ, G, X, A∃).
  -- σ (kind 1): the only K-map is σ : K →+* ℚ_p (the realized or reading embedding; T1's σ, steps 1–6, B1/B2, the
  -- tubes, the sheets, PointCount/RationalPt), as milestone 2's σ rows
  -- (B5's five and C2's nine, 2026-12-09, after the sign-off: leftInv_of_det_unit and primeSearch_cofinite (signed
  -- statements) and their lemmas in M4/B5.lean and M4/C2.lean)
  -- (P2's I8 seven, 2026-12-09: the residue map on σ's integral subring and check (i), M4/P2/CheckI.lean)
  (`Risch.AlgC.M4.P2.checkIK_iff, "σ"),
  (`Risch.AlgC.M4.P2.mem_intSub, "σ"),
  (`Risch.AlgC.M4.P2.polyIntK_iff, "σ"),
  (`Risch.AlgC.M4.P2.polyZeroK_iff, "σ"),
  (`Risch.AlgC.M4.P2.resHom_apply, "σ"),
  (`Risch.AlgC.M4.P2.resPoly_map, "σ"),
  (`Risch.AlgC.M4.P2.res_zero, "σ"),
  -- (P2's I1/I3 five, 2026-12-09: integrality at σ and H4's smoothness mod p, M4/P2/Bridge.lean)
  (`Risch.AlgC.M4.P2.bivIntK_of, "σ"),
  (`Risch.AlgC.M4.P2.intB_bivL, "σ"),
  (`Risch.AlgC.M4.P2.intB_mapC, "σ"),
  (`Risch.AlgC.M4.P2.intB_of_int, "σ"),
  (`Risch.AlgC.M4.P2.smoothProjP_of, "σ"),
  -- (P3's H3, 2026-12-09: Trager's system (11) mod V through a ℂ_p-point and a parametrization, M4/P3/H3.lean)
  (`Risch.AlgC.M4.P3.S23_point, "σ"),
  (`Risch.AlgC.M4.P3.S4_identity, "σ"),
  (`Risch.AlgC.M4.P3.cc_eX, "σ"),
  (`Risch.AlgC.M4.P3.deriv_eval₂, "σ"),
  (`Risch.AlgC.M4.P3.deriv_εK, "σ"),
  (`Risch.AlgC.M4.P3.dvd_of_trager, "σ"),
  (`Risch.AlgC.M4.P3.eval₂_eq_aeval, "σ"),
  (`Risch.AlgC.M4.P3.matId_series, "σ"),
  (`Risch.AlgC.M4.P3.order_eX_root, "σ"),
  (`Risch.AlgC.M4.P3.smoothCp_of_cert, "σ"),
  -- (P3's H1, 2026-12-09: E·(yⁱ)′ integral through a ℂ_p-point and B1, M4/P3/H1.lean)
  (`Risch.AlgC.M4.P3.order_Fy_le, "σ"),
  (`Risch.AlgC.M4.P3.order_εK_of_val, "σ"),
  (`Risch.AlgC.M4.P3.val_EFx_le, "σ"),
  (`Risch.AlgC.M4.P3.εK_C, "σ"),
  (`Risch.AlgC.M4.P3.εK_Fy_ne, "σ"),
  (`Risch.AlgC.M4.W_dist, "σ"),
  (`Risch.AlgC.M4.asIdeal_eq_of_over, "σ"),
  (`Risch.AlgC.M4.b1_main, "σ"),
  (`Risch.AlgC.M4.b2_main, "σ"),
  (`Risch.AlgC.M4.bivσ_C, "σ"),
  (`Risch.AlgC.M4.bivσ_bXA, "σ"),
  (`Risch.AlgC.M4.bivσ_map, "σ"),
  (`Risch.AlgC.M4.bivσ_monic, "σ"),
  (`Risch.AlgC.M4.cc_εB, "σ"),
  (`Risch.AlgC.M4.cc_εK, "σ"),
  (`Risch.AlgC.M4.charpolyAt_placeAt, "σ"),
  (`Risch.AlgC.M4.charpolyAt_root, "σ"),
  (`Risch.AlgC.M4.chart_contra, "σ"),
  (`Risch.AlgC.M4.checkI_inDisc, "σ"),
  (`Risch.AlgC.M4.checkI_root, "σ"),
  (`Risch.AlgC.M4.coeff_bivσ, "σ"),
  (`Risch.AlgC.M4.coeff_coeff_liftB, "σ"),
  (`Risch.AlgC.M4.coeff_coeff_redBivσ, "σ"),
  (`Risch.AlgC.M4.coeff_liftB, "σ"),
  (`Risch.AlgC.M4.coeff_polyσ, "σ"),
  (`Risch.AlgC.M4.coeff_redB_bivOfVec, "σ"),
  (`Risch.AlgC.M4.coeff_redB_bivOfVec_ge, "σ"),
  (`Risch.AlgC.M4.d_eq, "σ"),
  (`Risch.AlgC.M4.derivX_bivσ_map, "σ"),
  (`Risch.AlgC.M4.derivative_bivσ_map, "σ"),
  (`Risch.AlgC.M4.embσ_eq, "σ"),
  (`Risch.AlgC.M4.evB_eq_evK, "σ"),
  (`Risch.AlgC.M4.evB_mk, "σ"),
  (`Risch.AlgC.M4.evB_of_mem, "σ"),
  (`Risch.AlgC.M4.evK_bXA, "σ"),
  (`Risch.AlgC.M4.evK_bYA, "σ"),
  (`Risch.AlgC.M4.evalAt_bivOfVec, "σ"),
  (`Risch.AlgC.M4.evalAt_map_eq, "σ"),
  (`Risch.AlgC.M4.evalSer_bivσ, "σ"),
  (`Risch.AlgC.M4.evalSer_bivσ_eq, "σ"),
  (`Risch.AlgC.M4.exists_over, "σ"),
  (`Risch.AlgC.M4.exists_placeAt, "σ"),
  (`Risch.AlgC.M4.fibre_root, "σ"),
  (`Risch.AlgC.M4.finrank_placeAt, "σ"),
  (`Risch.AlgC.M4.intB_of_list, "σ"),
  (`Risch.AlgC.M4.int_bConst, "σ"),
  (`Risch.AlgC.M4.int_bXA, "σ"),
  (`Risch.AlgC.M4.int_bivOfVec, "σ"),
  (`Risch.AlgC.M4.int_derivative, "σ"),
  (`Risch.AlgC.M4.int_monomial, "σ"),
  (`Risch.AlgC.M4.irreducible_redB, "σ"),
  (`Risch.AlgC.M4.jz_eval_bivσ, "σ"),
  (`Risch.AlgC.M4.jz_toZp, "σ"),
  (`Risch.AlgC.M4.leftInv_of_det_unit, "σ"),
  (`Risch.AlgC.M4.leftInv_of_det_unit_aux, "σ"),
  (`Risch.AlgC.M4.liftB_map, "σ"),
  (`Risch.AlgC.M4.liftB_unique, "σ"),
  (`Risch.AlgC.M4.natDegree_bivσ, "σ"),
  (`Risch.AlgC.M4.ncard_overPlC, "σ"),
  (`Risch.AlgC.M4.normCoord_root, "σ"),
  (`Risch.AlgC.M4.norm_embC, "σ"),
  (`Risch.AlgC.M4.norm_embσ, "σ"),
  (`Risch.AlgC.M4.norm_eval_coeff_le, "σ"),
  (`Risch.AlgC.M4.norm_inv_entry_le, "σ"),
  (`Risch.AlgC.M4.norm_taylorEntry_le, "σ"),
  (`Risch.AlgC.M4.orderAt_eq, "σ"),
  (`Risch.AlgC.M4.orderAt_le, "σ"),
  (`Risch.AlgC.M4.order_normCoord_ge, "σ"),
  (`Risch.AlgC.M4.order_of_not_over, "σ"),
  (`Risch.AlgC.M4.order_parAt_eq_val, "σ"),
  (`Risch.AlgC.M4.order_tubeNorm_bXA, "σ"),
  (`Risch.AlgC.M4.overA, "σ"),
  (`Risch.AlgC.M4.over_unique, "σ"),
  (`Risch.AlgC.M4.pZeroK_zero, "σ"),
  (`Risch.AlgC.M4.pkPrime, "σ"),
  (`Risch.AlgC.M4.pkPrime_of_steps, "σ"),
  (`Risch.AlgC.M4.pk_step1, "σ"),
  (`Risch.AlgC.M4.pk_step234, "σ"),
  (`Risch.AlgC.M4.pk_step56, "σ"),
  (`Risch.AlgC.M4.place_facts, "σ"),
  (`Risch.AlgC.M4.point_identity, "σ"),
  (`Risch.AlgC.M4.polyσ_map_jz, "σ"),
  (`Risch.AlgC.M4.polyσ_map_toZMod, "σ"),
  (`Risch.AlgC.M4.polyσ_monic, "σ"),
  (`Risch.AlgC.M4.primeSearch_cofinite, "σ"),
  (`Risch.AlgC.M4.primeSearch_cofinite_aux, "σ"),
  -- (P6, 2026-12-10: C2's companion for F̄_n(1, ·) separable mod p, σ as C2's rows)
  (`Risch.AlgC.M4.P6.primeSearch_topSep, "σ"),
  (`Risch.AlgC.M4.P6.topF_sep_red, "σ"),
  (`Risch.AlgC.M4.pt_of_overA, "σ"),
  (`Risch.AlgC.M4.ptsE_over, "σ"),
  (`Risch.AlgC.M4.redB_Psi, "σ"),
  (`Risch.AlgC.M4.redB_map_zmodK, "σ"),
  (`Risch.AlgC.M4.redBivσ_eq, "σ"),
  (`Risch.AlgC.M4.redBivσ_mapC, "σ"),
  (`Risch.AlgC.M4.redBivσ_subTopF, "σ"),
  (`Risch.AlgC.M4.redBivσ_topF, "σ"),
  (`Risch.AlgC.M4.residue_zero, "σ"),
  (`Risch.AlgC.M4.root_of_overPlC, "σ"),
  (`Risch.AlgC.M4.sheet_red, "σ"),
  (`Risch.AlgC.M4.smoothCp_of_goodRed, "σ"),
  (`Risch.AlgC.M4.smooth_K, "σ"),
  (`Risch.AlgC.M4.smooth_aff_red, "σ"),
  (`Risch.AlgC.M4.smooth_inf_red, "σ"),
  (`Risch.AlgC.M4.smooth_of_goodRed, "σ"),
  (`Risch.AlgC.M4.smooth_of_goodRed', "σ"),
  (`Risch.AlgC.M4.step1_main, "σ"),
  (`Risch.AlgC.M4.step234_main, "σ"),
  (`Risch.AlgC.M4.step56_main, "σ"),
  (`Risch.AlgC.M4.step5_main, "σ"),
  (`Risch.AlgC.M4.sum_over_le, "σ"),
  (`Risch.AlgC.M4.sum_ptsE, "σ"),
  (`Risch.AlgC.M4.taylorEntry_embC, "σ"),
  (`Risch.AlgC.M4.taylorEntry_embC', "σ"),
  (`Risch.AlgC.M4.toZMod_toZp, "σ"),
  (`Risch.AlgC.M4.tubeNorm_bXA, "σ"),
  (`Risch.AlgC.M4.tube_count, "σ"),
  (`Risch.AlgC.M4.εB_mk, "σ"),
  -- G: generic in the map (any R →+* S, L →+* L', K →+* L, k →+* AlgebraicClosure k, B →+* L, OC C →+* T, the sheet
  -- embeddings' φ, Lemma 5's recentring map between ℤ_p- and ℂ_p-power series), or Algebra ℚ L / Algebra K Ω instances
  -- (classPB_iff's rows over ℚ; isIntegral_snd generic in the K-algebra)
  (`Risch.AlgC.M4.FactorLift.lift2, "G"),
  -- (P2's I7, 2026-12-09: generic in the finite extension's [Algebra K L], M4/P2/Norm.lean)
  (`Risch.AlgC.M4.P2.charpoly_leftMulMatrix_eq_minpoly_pow, "G"),
  -- (P3's derivP, 2026-12-09: only their auto-generated simp lemmas bind a map, the scalar tower ℚ[X] → ℚ(x) → FF C;
  -- M4/P3/DerivP.lean)
  (`Risch.AlgC.M4.P3.derivP_eq_matId, "G"),
  (`Risch.AlgC.M4.P3.resP_ne, "G"),
  -- (P3-S2, 2026-12-09: the same scalar tower in an auto-generated simp lemma; M4/P3/HermProof.lean)
  (`Risch.AlgC.M4.P3.checkHerm_of_val, "G"),
  -- (P4's L1, 2026-12-10: generic in [Algebra ℚ L] (smoothness over any field) and in the realization's
  -- [Algebra Ck L]; M4/P4/Irr.lean)
  (`Risch.AlgC.M4.P4.evalAt_map_any, "G"),
  (`Risch.AlgC.M4.P4.affine_of_gcd, "G"),
  (`Risch.AlgC.M4.P4.fK_irreducible_P, "G"),
  (`Risch.AlgC.M4.P4.deg_P, "G"),
  -- (P4's L2–L4 and P4-S4, 2026-12-10: generic in [Algebra ℚ A] (series identities over any field) and in the
  -- realization's [Algebra Ck L]; M4/P4/Branch.lean, BranchInf.lean)
  (`Risch.AlgC.M4.P4.recip_eval, "G"),
  (`Risch.AlgC.M4.P4.atInf_eval, "G"),
  (`Risch.AlgC.M4.P4.exists_place_fin, "G"),
  (`Risch.AlgC.M4.P4.exists_place_inf, "G"),
  (`Risch.AlgC.M4.P4.embOver_fin, "G"),
  (`Risch.AlgC.M4.P4.embOver_inf, "G"),
  (`Risch.AlgC.M4.P4.p_complete, "G"),
  (`Risch.AlgC.M4.P4.elementary_iff_of_residueFree_P, "G"),
  -- (P4's L7 finite part, 2026-12-10: the realization's [Algebra Ck L]; M4/P4/ResFin.lean)
  (`Risch.AlgC.M4.P4.φ_curve, "G"),
  (`Risch.AlgC.M4.P4.eVal_gP, "G"),
  (`Risch.AlgC.M4.P4.gVal_herm, "G"),
  (`Risch.AlgC.M4.P4.y_reg_P, "G"),
  (`Risch.AlgC.M4.P4.res_fin_P, "G"),
  (`Risch.AlgC.M4.P4.res_g_fin, "G"),
  -- (P4's L7 at infinity, 2026-12-10: the realization's [Algebra Ck L]; M4/P4/ResInf.lean)
  (`Risch.AlgC.M4.P4.GReal_ringHom_ext, "G"),
  (`Risch.AlgC.M4.P4.isTransc_φx, "G"),
  (`Risch.AlgC.M4.P4.res_inf, "G"),
  -- (P4's bridge and P4-S1, 2026-12-10: the realization's [Algebra Ck L]; aEvalP_eq only through an auto-generated simp
  -- lemma; M4/P4/Bridge.lean, S1.lean)
  (`Risch.AlgC.M4.P4.branch_of_place, "G"),
  (`Risch.AlgC.M4.P4.rho_res, "G"),
  (`Risch.AlgC.M4.P4.aEvalP_eq, "G"),
  (`Risch.AlgC.M4.P4.res_root_P, "G"),
  (`Risch.AlgC.M4.P4.res_root_P', "G"),
  -- (P4-S2/S3, 2026-12-10: the realization's [Algebra Ck L], and exists_algReal_P's ∃ over it; M4/P4/S23.lean)
  (`Risch.AlgC.M4.P4.exists_algReal_P, "G"),
  (`Risch.AlgC.M4.P4.fin_value, "G"),
  (`Risch.AlgC.M4.P4.inf_value, "G"),
  -- (P5-L1, 2026-12-10: the realization's [Algebra Ck L], and Ck[X] →ₐ[Ck] L (aeval x); M4/P5/Coord.lean)
  (`Risch.AlgC.M4.P5.integral_of_orders_P, "G"),
  (`Risch.AlgC.M4.P5.coord_poly_P, "G"),
  (`Risch.AlgC.M4.P5.nn_of_deriv, "G"),
  (`Risch.AlgC.M4.P5.nn_fin_r, "G"),
  (`Risch.AlgC.M4.P5.nn_rL_inf, "G"),
  (`Risch.AlgC.M4.P5.nn_anti_inf, "G"),
  (`Risch.AlgC.M4.P5.deg_step, "G"),
  (`Risch.AlgC.M4.P5.deg_bound_P, "G"),
  (`Risch.AlgC.M4.P5.antideriv_P, "G"),
  (`Risch.AlgC.M4.P5.vx_eq_vxH, "G"),
  (`Risch.AlgC.M4.P5.vxH_pC, "G"),
  (`Risch.AlgC.M4.P5.vxH_pX, "G"),
  (`Risch.AlgC.M4.P5.vx_eq_aeval, "G"),
  (`Risch.AlgC.M4.P5.deriv_y_pow, "G"),
  (`Risch.AlgC.M4.P5.col_identity, "G"),
  (`Risch.AlgC.M4.P5.coord_unique_P, "G"),
  (`Risch.AlgC.M4.P5.deriv_wsum, "G"),
  (`Risch.AlgC.M4.P5.aeval_x_ne, "G"),
  (`Risch.AlgC.M4.P5.wsum_iff, "G"),
  (`Risch.AlgC.M4.P5.linP_iff, "G"),
  (`Risch.AlgC.M4.P5.sol_deriv, "G"),
  (`Risch.AlgC.M4.P5.eval_antiP, "G"),
  (`Risch.AlgC.M4.P5.residueFreeP_holds, "G"),
  -- (P6, Riemann's inequality on P, 2026-12-10: generic in the field map (φ : E →+* E', σ : L →ₐ[k] K,
  -- algebraMap k K) and the class fields k⟮ξ, η⟯; M4/P6/Ord, Inf, Model, RiemConj, RiemHelp, Riemann)
  (`Risch.AlgC.M4.P6.D_conjK, "G"),
  (`Risch.AlgC.M4.P6.Dinf_conjK, "G"),
  (`Risch.AlgC.M4.P6.aff_setup, "G"),
  (`Risch.AlgC.M4.P6.bivOfVec_map, "G"),
  (`Risch.AlgC.M4.P6.brInf_mapP, "G"),
  (`Risch.AlgC.M4.P6.brX_mapP, "G"),
  (`Risch.AlgC.M4.P6.brY_mapP, "G"),
  (`Risch.AlgC.M4.P6.cAff_conjK, "G"),
  (`Risch.AlgC.M4.P6.aeval_eq_eval₂_map, "G"),
  (`Risch.AlgC.M4.P6.exists_unif_poly, "G"),
  (`Risch.AlgC.M4.P6.evalSerL_toPoly_map, "G"),
  (`Risch.AlgC.M4.P6.evalSerL_bivLL, "G"),
  (`Risch.AlgC.M4.P6.oCompX_spec, "G"),
  (`Risch.AlgC.M4.P6.oEvalF_spec, "G"),
  (`Risch.AlgC.M4.P6.hList_spec, "G"),
  (`Risch.AlgC.M4.P6.evalSerL_bVec, "G"),
  (`Risch.AlgC.M4.P6.rowsPlace_coeff, "G"),
  (`Risch.AlgC.M4.P6.oEv_lin, "G"),
  (`Risch.AlgC.M4.P6.rowsPlace_ge_y, "G"),
  (`Risch.AlgC.M4.P6.rowsPlace_ge_x, "G"),
  (`Risch.AlgC.M4.P6.rowsPlace_of_coeff, "G"),
  (`Risch.AlgC.M4.P6.branchP_parP, "G"),
  (`Risch.AlgC.M4.P6.rowsPlace_ge, "G"),
  (`Risch.AlgC.M4.P6.rowsPlace_of_ord, "G"),
  (`Risch.AlgC.M4.P6.oEvalPt_spec, "G"),
  (`Risch.AlgC.M4.P6.oInvP_spec, "G"),
  (`Risch.AlgC.M4.P6.bivLL_dY, "G"),
  (`Risch.AlgC.M4.P6.bivLL_dX, "G"),
  (`Risch.AlgC.M4.P6.ptOK_of, "G"),
  (`Risch.AlgC.M4.P6.tube_order_eq, "G"),
  (`Risch.AlgC.M4.P6.rowsInf_ge, "G"),
  (`Risch.AlgC.M4.P6.rowsInf_of_ord, "G"),
  (`Risch.AlgC.M4.P6.redDivσP_zero, "σ"),
  (`Risch.AlgC.M4.P6.frob_comp_algebraMap, "G"),
  (`Risch.AlgC.M4.P6.map_frob_fixed, "G"),
  (`Risch.AlgC.M4.P6.mapB_frob_fixed, "G"),
  (`Risch.AlgC.M4.P6.onCurveP_frob, "G"),
  (`Risch.AlgC.M4.P6.ordP_frob, "G"),
  (`Risch.AlgC.M4.P6.exists_clear_polesP, "G"),
  (`Risch.AlgC.M4.P6.mem_image_decodeP, "G"),
  (`Risch.AlgC.M4.P6.mem_rtInfP, "G"),
  (`Risch.AlgC.M4.P6.aInfP_apply, "G"),
  (`Risch.AlgC.M4.P6.degK3_aInfP, "G"),
  (`Risch.AlgC.M4.P6.aInfP_frob, "G"),
  (`Risch.AlgC.M4.P6.rtInfP_card, "G"),
  (`Risch.AlgC.M4.P6.card_codesP, "G"),
  (`Risch.AlgC.M4.P6.mem_codesP, "G"),
  (`Risch.AlgC.M4.P6.torsion_of_frob_countP, "G"),
  (`Risch.AlgC.M4.P6.ordFuelP_bound, "G"),
  (`Risch.AlgC.M4.P6.evalAt_map_eqτ, "σ"),
  (`Risch.AlgC.M4.P6.evalAt_bivOfVecτ, "σ"),
  (`Risch.AlgC.M4.P6.overPlσP_of_hom, "X"),
  (`Risch.AlgC.M4.P6.exists_hom_of_overPlσP, "A∃"),
  (`Risch.AlgC.M4.P6.hom_eq_of_ptP, "X"),
  (`Risch.AlgC.M4.P6.ncard_overPlσP, "σ"),
  (`Risch.AlgC.M4.P6.embAtτ_ev, "G"),
  (`Risch.AlgC.M4.P6.overPlσP_iff_root, "G"),
  (`Risch.AlgC.M4.P6.evKσ_zero, "G"),
  (`Risch.AlgC.M4.P6.inf_clause_iff, "G"),
  (`Risch.AlgC.M4.P6.overPlσP_inf_iff, "G"),
  (`Risch.AlgC.M4.P6.overPlσP_inf_iff_P, "G"),
  (`Risch.AlgC.M4.P6.embC_eq, "σ"),
  (`Risch.AlgC.M4.P6.overPlC_of_overPlσP, "σ"),
  (`Risch.AlgC.M4.P6.mult_eq_e_C, "σ"),
  (`Risch.AlgC.M4.P6.mult_eq_e, "σ"),
  (`Risch.AlgC.M4.P6.place_uniqueP, "G"),
  (`Risch.AlgC.M4.P6.evKσ_vecX, "G"),
  (`Risch.AlgC.M4.P6.norm_eval₂_le_one_of, "σ"),
  (`Risch.AlgC.M4.P6.intPoly_fibreP, "σ"),
  (`Risch.AlgC.M4.P6.coeff_int_of_polyInt, "σ"),
  (`Risch.AlgC.M4.P6.pt_factsP, "σ"),
  (`Risch.AlgC.M4.P6.ptsRedσP_apply, "σ"),
  (`Risch.AlgC.M4.P6.ptsRedσP_eq_zero, "σ"),
  (`Risch.AlgC.M4.P6.redDivσP_apply, "σ"),
  (`Risch.AlgC.M4.P6.overPlσP_finite_inl, "σ"),
  (`Risch.AlgC.M4.P6.redDivσP_at_fin, "σ"),
  (`Risch.AlgC.M4.P6.overPlσP_finite_inr, "σ"),
  (`Risch.AlgC.M4.P6.redDivσP_at_inf, "σ"),
  (`Risch.AlgC.M4.P6.ncard_ptsP_fin, "G"),
  (`Risch.AlgC.M4.P6.fst_eq_zero_of_inf, "G"),
  (`Risch.AlgC.M4.P6.ncard_ptsP_inf, "G"),
  (`Risch.AlgC.M4.P6.degK3_ptsRedσP, "σ"),
  (`Risch.AlgC.M4.P6.degK3_redDivσP, "σ"),
  (`Risch.AlgC.M4.P6.redDivσP_deg, "σ"),
  (`Risch.AlgC.M4.P6.roots_redPolyσ, "σ"),
  (`Risch.AlgC.M4.P6.ptsRedσP_witnessed, "σ"),
  (`Risch.AlgC.M4.P6.ptsRedσP_witnessed_inf, "σ"),
  (`Risch.AlgC.M4.P6.exists_ptsRedσP_ne, "σ"),
  (`Risch.AlgC.M4.P6.redDivσP_frob, "σ"),
  (`Risch.AlgC.M4.P6.redDivσP_alg, "σ"),
  (`Risch.AlgC.M4.P6.rd_evalAtP, "σ"),
  (`Risch.AlgC.M4.P6.redDivσP_onCurve, "σ"),
  (`Risch.AlgC.M4.P6.exists_listed_of_ptP, "G"),
  (`Risch.AlgC.M4.P6.polyIntK_of_coeff, "σ"),
  (`Risch.AlgC.M4.P6.bivLL_redListP, "σ"),
  (`Risch.AlgC.M4.P6.redBivσ_Fst, "σ"),
  (`Risch.AlgC.M4.P6.bivLL_redListP_inf, "σ"),
  (`Risch.AlgC.M4.P6.redP_fibreP, "σ"),
  (`Risch.AlgC.M4.P6.red_fibre_pt, "σ"),
  (`Risch.AlgC.M4.P6.redP_topF, "σ"),
  (`Risch.AlgC.M4.P6.red_inf_pt, "σ"),
  (`Risch.AlgC.M4.P6.hmultK_of, "σ"),
  (`Risch.AlgC.M4.P6.hge_fibP, "σ"),
  (`Risch.AlgC.M4.P6.redBivσ_facts, "σ"),
  (`Risch.AlgC.M4.P6.hge_offP, "σ"),
  (`Risch.AlgC.M4.P6.hge_infP, "σ"),
  (`Risch.AlgC.M4.P6.ordRedP_sound_raw, "σ"),
  (`Risch.AlgC.M4.P6.RedHypP.intF, "σ"),
  (`Risch.AlgC.M4.P6.RedHypP.good, "σ"),
  (`Risch.AlgC.M4.P6.RedHypP.topSep, "σ"),
  (`Risch.AlgC.M4.P6.RedHypP.hint, "σ"),
  (`Risch.AlgC.M4.P6.RedHypP.hintInf, "σ"),
  (`Risch.AlgC.M4.P6.RedHypP.piInt, "σ"),
  (`Risch.AlgC.M4.P6.RedHypP.piSep, "σ"),
  (`Risch.AlgC.M4.P6.RedHypP.ok, "σ"),
  (`Risch.AlgC.M4.P6.RedHypP.okInf, "σ"),
  (`Risch.AlgC.M4.P6.RedHypP.hF, "σ"),
  (`Risch.AlgC.M4.P6.oEv_witness, "σ"),
  (`Risch.AlgC.M4.P6.hokP_of, "σ"),
  (`Risch.AlgC.M4.P6.hokInfP_of, "σ"),
  (`Risch.AlgC.M4.P6.ordRedP_sound, "σ"),
  (`Risch.AlgC.M4.P6.pt_root_injP, "G"),
  (`Risch.AlgC.M4.P6.sep_of_rd_inj, "σ"),
  (`Risch.AlgC.M4.P6.musepP, "σ"),
  (`Risch.AlgC.M4.P6.musepInfP, "σ"),
  (`Risch.AlgC.M4.P6.qD_at_pt, "σ"),
  (`Risch.AlgC.M4.P6.domP, "σ"),
  (`Risch.AlgC.M4.P6.exists_b_of_linEqP, "σ"),
  (`Risch.AlgC.M4.P6.lift_witP, "σ"),
  (`Risch.AlgC.M4.P6.lift_wit_infP, "σ"),
  (`Risch.AlgC.M4.P6.topF_rd_root, "σ"),
  (`Risch.AlgC.M4.P6.solvable_of_linEqP, "σ"),
  (`Risch.AlgC.M4.P6.ordRedP_complete, "σ"),
  (`Risch.AlgC.M4.P6.dXL_mapP, "G"),
  (`Risch.AlgC.M4.P6.derivative_mapP, "G"),
  (`Risch.AlgC.M4.P6.evalAt_mapP, "G"),
  (`Risch.AlgC.M4.P6.evalSerL_mapP, "G"),
  (`Risch.AlgC.M4.P6.evalSerL_smul, "G"),
  (`Risch.AlgC.M4.P6.exists_condInf, "G"),
  (`Risch.AlgC.M4.P6.exists_condP, "G"),
  (`Risch.AlgC.M4.P6.map_algHom_biv, "G"),
  (`Risch.AlgC.M4.P6.map_algHom_poly, "G"),
  (`Risch.AlgC.M4.P6.onCurve_conjK, "G"),
  (`Risch.AlgC.M4.P6.oqP_conj, "G"),
  (`Risch.AlgC.M4.P6.ordAff_algHom, "G"),
  (`Risch.AlgC.M4.P6.ordAff_mapP, "G"),
  (`Risch.AlgC.M4.P6.ordAff_transfer, "G"),
  (`Risch.AlgC.M4.P6.ordInf_mapP, "G"),
  (`Risch.AlgC.M4.P6.riemann_P, "G"),
  (`Risch.AlgC.M4.P6.root_conjK, "G"),
  (`Risch.AlgC.M4.P6.root_conjK', "G"),
  (`Risch.AlgC.M4.P6.shiftX_mapP, "G"),
  (`Risch.AlgC.M4.P6.shiftY_mapP, "G"),
  (`Risch.AlgC.M4.P6.smooth_of_map, "G"),
  (`Risch.AlgC.M4.P6.topF_mapP, "G"),
  (`Risch.AlgC.M4.P6.vStar_map, "G"),
  (`Risch.AlgC.M4.P6.vStar_order_transfer, "G"),
  (`Risch.AlgC.M4.P6.vStar_smul, "G"),
  (`Risch.AlgC.M4.P6.evalSerL_bivCoordP, "G"),
  (`Risch.AlgC.M4.P6.val_coordsQ, "G"),
  (`Risch.AlgC.M4.P6.val_coordsNF, "G"),
  (`Risch.AlgC.M4.P6.not_root_of_ne, "G"),
  (`Risch.AlgC.M4.P6.mult_of_factorsσ, "G"),
  (`Risch.AlgC.M4.P6.mult_of_factors, "G"),
  (`Risch.AlgC.M4.P6.deriv_ne_of_sep, "G"),
  (`Risch.AlgC.M4.P6.bivCoordP_coordsQ, "G"),
  (`Risch.AlgC.M4.P6.bivCoordP_coordsNF, "G"),
  (`Risch.AlgC.M4.P7.ne_zero_of_resultant, "G"),
  (`Risch.AlgC.M4.P7.res_ne_zero_of_map, "G"),
  (`Risch.AlgC.M4.P7.wPk_map, "G"),
  (`Risch.AlgC.M4.P7.hmon_map, "G"),
  (`Risch.AlgC.M4.P7.map_shift_eval, "G"),
  (`Risch.AlgC.M4.P7.coeff_zLiftB, "σ"),
  (`Risch.AlgC.M4.P7.zLiftB_map_ι, "σ"),
  (`Risch.AlgC.M4.P7.zLiftB_map_red, "σ"),
  (`Risch.AlgC.M4.P7.taylorEntry_red, "σ"),
  (`Risch.AlgC.M4.P7.hrank_of_leftInv, "σ"),
  (`Risch.AlgC.M4.P7.ordAff_val_fin, "σ"),
  (`Risch.AlgC.M4.P7.ordInf_val, "σ"),
  (`Risch.AlgC.M4.P7.exists_pow_int, "σ"),
  (`Risch.AlgC.M4.P7.exists_coords_int, "σ"),
  (`Risch.AlgC.M4.P7.bivOfVec_map, "G"),
  (`Risch.AlgC.M4.P7.exists_infPlace, "G"),
  (`Risch.AlgC.M4.P7.untop_ordP_over, "σ"),
  (`Risch.AlgC.M4.P7.finite_over, "σ"),
  (`Risch.AlgC.M4.P7.place_unique, "σ"),
  (`Risch.AlgC.M4.P7.degK3_liftDivP_nonneg, "σ"),
  (`Risch.AlgC.M4.P7.liftDivP_apply_sum, "G"),
  (`Risch.AlgC.M4.P7.ncard_over, "G"),
  (`Risch.AlgC.M4.P7.degK3_liftDivP_eq, "G"),
  (`Risch.AlgC.M4.P7.overPlσP_map_iff, "G"),
  (`Risch.AlgC.M4.P7.root_of_over, "G"),
  (`Risch.AlgC.M4.P7.exists_q₀, "G"),
  (`Risch.AlgC.M4.P7.place_uniqueτ, "G"),
  (`Risch.AlgC.M4.P7.cstK_map, "G"),
  (`Risch.AlgC.M4.P7.onCurve_of_over, "G"),
  (`Risch.AlgC.M4.P7.exists_mem_LSpace, "σ"),
  (`Risch.AlgC.M4.P7.exists_reducedP, "σ"),
  (`Risch.AlgC.M4.P7.hom_eval_shS, "G"),
  (`Risch.AlgC.M4.P7.map_swap, "G"),
  (`Risch.AlgC.M4.P7.sh_map, "G"),
  (`Risch.AlgC.M4.P7.val_prim, "σ"),
  (`Risch.AlgC.M4.P7.bivσ_map_red, "σ"),
  (`Risch.AlgC.M4.P7.bivσ_map_psi, "σ"),
  (`Risch.AlgC.M4.P7.psi_toZp, "σ"),
  (`Risch.AlgC.M4.P8.center_over_fin_K, "G"),
  (`Risch.AlgC.M4.P8.coeff0_sum_eval₂, "G"),
  (`Risch.AlgC.M4.P8.avg_step, "G"),
  (`Risch.AlgC.M4.P8.eval₂_mapP, "G"),
  (`Risch.AlgC.M4.P8.eval₂_zero_of_dvd, "G"),
  (`Risch.AlgC.M4.P8.res_at_bc, "G"),
  (`Risch.AlgC.M4.P8.mem_of_root_K, "G"),
  (`Risch.AlgC.M4.P8.res_resDivPK_fin, "G"),
  (`Risch.AlgC.M4.P8.center_inf_K, "G"),
  (`Risch.AlgC.M4.P8.coeff_zero_of_DOverK_any, "G"),
  (`Risch.AlgC.M4.P8.resDivPK_spec, "G"),
  (`Risch.AlgC.M4.P8.res_resDivPK_inf, "G"),
  (`Risch.AlgC.M4.P8.branchA_map, "G"),
  (`Risch.AlgC.M4.P8.constantCoeff_map', "G"),
  (`Risch.AlgC.M4.P8.detK_map, "G"),
  (`Risch.AlgC.M4.P8.evalAt_map, "G"),
  (`Risch.AlgC.M4.P8.evalSerL_map, "G"),
  (`Risch.AlgC.M4.P8.fibre_map, "G"),
  (`Risch.AlgC.M4.P8.powerSeries_map_inv, "G"),
  (`Risch.AlgC.M4.P8.taylorEntry_map, "G"),
  (`Risch.AlgC.M4.P8.taylorP_map, "G"),
  (`Risch.AlgC.M4.P8.exists_compositumP, "G"),
  (`Risch.AlgC.M4.P8.torsion_iff_red_extK, "σ"),
  (`Risch.AlgC.M4.P8.curveMap_comp, "G"),
  (`Risch.AlgC.M4.P8.eq_nfSigma, "σ"),
  (`Risch.AlgC.M4.P8.good_of_primeTestsRBP, "σ"),
  (`Risch.AlgC.M4.P8.redBivσ_curveMap, "σ"),
  (`Risch.AlgC.M4.P8.redPolyσ_map, "σ"),
  (`Risch.AlgC.M4.P8.bc_FCk, "G"),
  (`Risch.AlgC.M4.P8.const_of_noPoles_P, "G"),
  (`Risch.AlgC.M4.P8.dplace_of_embK_P, "G"),
  (`Risch.AlgC.M4.P8.dplace_of_embK_inf_P, "G"),
  (`Risch.AlgC.M4.P8.mem_of_order_pos_K, "G"),
  (`Risch.AlgC.M4.P8.cl_finK_P, "G"),
  (`Risch.AlgC.M4.P8.cl_infK_P, "G"),
  (`Risch.AlgC.M4.P8.dplace_surjK_P, "G"),
  (`Risch.AlgC.M4.P8.principal_descent_PK, "G"),
  (`Risch.AlgC.M4.P8.res_isAlgebraic_P, "G"),
  (`Risch.AlgC.M4.P8.torsion_of_elementary_PK, "G"),
  (`Risch.AlgC.M4.P8.degP_principal_redHyp, "σ"),
  (`Risch.AlgC.M4.P8.rb_notPrinP, "G"),
  (`Risch.AlgC.M4.P8.logBlocks_resP, "G"),
  (`Risch.AlgC.M4.P8.rb_block_neP, "G"),
  (`Risch.AlgC.M4.P8.rb_hu_coreP, "G"),
  (`Risch.AlgC.M4.P8.gVal_remTailB, "G"),
  (`Risch.AlgC.M4.P8.hasElem_sub_blocks, "G"),
  (`Risch.AlgC.M4.P8.rbBranchP_holds, "G"),
  (`Risch.AlgC.M4.P8.remTailB_integral, "G"),
  (`Risch.AlgC.M4.P8.remTailB_notElem, "G"),
  (`Risch.AlgC.M4.P8.remTailB_rf, "G"),
  (`Risch.AlgC.M4.P8.trager_span_any, "G"),
  (`Risch.AlgC.M4.P8.derZ_val, "G"),
  (`Risch.AlgC.M4.P8.evZ_C_pC, "G"),
  (`Risch.AlgC.M4.P8.evZ_dxZ_P, "G"),
  (`Risch.AlgC.M4.P8.evZ_mem_P, "G"),
  (`Risch.AlgC.M4.P8.ldTrP_val, "G"),
  (`Risch.AlgC.M4.P8.row_mulZ, "G"),
  (`Risch.AlgC.M4.P8.vx_Dy_ne, "G"),
  (`Risch.AlgC.M4.P8.vx_derivative_P, "G"),
  (`Risch.AlgC.M4.P8.yDN_val, "G"),
  (`Risch.AlgC.M4.P8.yNorm_mulP, "G"),
  (`Risch.AlgC.M4.P8.yNorm_neP, "G"),
  (`Risch.AlgC.M4.P8.yVal_ldyZ, "G"),
  (`Risch.AlgC.M4.P8.yVal_mulMatZ, "G"),
  (`Risch.AlgC.M4.P8.y_mul_y, "G"),
  (`Risch.AlgC.M4.P8.block_termsP, "G"),
  (`Risch.AlgC.M4.P8.eVal_foldl_bsubP, "G"),
  (`Risch.AlgC.M4.P8.gVal_remBlocksP, "G"),
  (`Risch.AlgC.M4.P8.kx_nil, "G"),
  (`Risch.AlgC.M4.P8.yVal_pCoordsZ, "G"),
  (`Risch.AlgC.M4.P8.yVal_yConstP, "G"),
  (`Risch.AlgC.M4.P8.evalAt_bc, "G"),
  (`Risch.AlgC.M4.P8.overPlσP_down, "G"),
  (`Risch.AlgC.M4.P8.pt_root_injective_P, "G"),
  (`Risch.AlgC.M4.P7.branch_core, "G"),
  (`Risch.AlgC.M4.P7.ratBranchP_holds, "G"),
  (`Risch.AlgC.M4.P7.ratTail_hres, "G"),
  (`Risch.AlgC.M4.P7.blockVal_log, "G"),
  (`Risch.AlgC.M4.P7.eVal_uδ, "G"),
  (`Risch.AlgC.M4.P7.embR_eq_toFF, "G"),
  (`Risch.AlgC.M4.P7.eval_bAElt_P, "G"),
  (`Risch.AlgC.M4.P7.ratTailP_holds, "G"),
  (`Risch.AlgC.M4.P7.toRem_ofRemP, "G"),
  (`Risch.AlgC.M4.P7.redPolyσ_fibre, "σ"),
  (`Risch.AlgC.M4.P7.degP_eq_zero_P, "G"),
  (`Risch.AlgC.M4.P7.exists_mem_L_P, "G"),
  (`Risch.AlgC.M4.P7.exists_embR_gVal, "G"),
  (`Risch.AlgC.M4.P7.res_unseen_P, "G"),
  (`Risch.AlgC.M4.P7.trager_P, "G"),
  (`Risch.AlgC.M4.P7.trager_of_any, "G"),
  (`Risch.AlgC.M4.P7.eVal_bReduce_P, "G"),
  (`Risch.AlgC.M4.P7.eVal_bsub_P, "G"),
  (`Risch.AlgC.M4.P7.eVal_ldP_P, "G"),
  (`Risch.AlgC.M4.P7.gVal_remIn_P, "G"),
  (`Risch.AlgC.M4.P7.gVal_remP, "G"),
  (`Risch.AlgC.M4.P7.principal_descent_P, "G"),
  (`Risch.AlgC.M4.P7.coord_poly_P, "G"),
  (`Risch.AlgC.M4.P7.noPole_P, "G"),
  (`Risch.AlgC.M4.P7.phi_psi_lsub, "G"),
  (`Risch.AlgC.M4.P7.mult_ge_of_branch, "G"),
  (`Risch.AlgC.M4.P7.phi_y_nonneg, "G"),
  (`Risch.AlgC.M4.P7.cl_inf_P, "G"),
  (`Risch.AlgC.M4.P7.dplace_of_emb_inf_P, "G"),
  (`Risch.AlgC.M4.P7.cl_fin_P, "G"),
  (`Risch.AlgC.M4.P7.dplace_of_emb_fin_P, "G"),
  (`Risch.AlgC.M4.P7.center_inf_over, "G"),
  (`Risch.AlgC.M4.P7.dplace_surj_P, "G"),
  (`Risch.AlgC.M4.P7.ord_x_neg_inf, "G"),
  (`Risch.AlgC.M4.P7.center_inf, "G"),
  (`Risch.AlgC.M4.P7.phi_eval₂_any, "G"),
  (`Risch.AlgC.M4.P7.resDivP_inf, "G"),
  (`Risch.AlgC.M4.P7.resDivP_spec, "G"),
  (`Risch.AlgC.M4.P7.res_inf_center, "G"),
  (`Risch.AlgC.M4.P7.mem_of_root, "G"),
  (`Risch.AlgC.M4.P7.phi_poly_eq, "G"),
  (`Risch.AlgC.M4.P7.resDivP_fin, "G"),
  (`Risch.AlgC.M4.P7.evalAt_bivL_map, "G"),
  (`Risch.AlgC.M4.P7.phi_poly_x, "G"),
  (`Risch.AlgC.M4.P7.center_over_fin, "G"),
  (`Risch.AlgC.M4.P7.coeff0_of_val_lt, "G"),
  (`Risch.AlgC.M4.P7.ord_nonneg_of_val, "G"),
  (`Risch.AlgC.M4.P7.phi_eval_bivar, "G"),
  (`Risch.AlgC.M4.P7.fibre_curveMap, "G"),
  (`Risch.AlgC.M4.P7.primeTestsExt_sound, "σ"),
  (`Risch.AlgC.M4.P7.suppTests_sound, "σ"),
  (`Risch.AlgC.M4.P7.torsion_iff_red_ext, "σ"),
  (`Risch.AlgC.M4.P7.bc_emb, "σ"),
  (`Risch.AlgC.M4.P7.bc_pts, "σ"),
  (`Risch.AlgC.M4.P7.bc_redDivσP, "σ"),
  (`Risch.AlgC.M4.P7.bc_e_one, "G"),
  (`Risch.AlgC.M4.P7.coeff_coeff_curveMap, "G"),
  (`Risch.AlgC.M4.P7.bc_cover, "G"),
  (`Risch.AlgC.M4.P7.bc_hcov, "G"),
  (`Risch.AlgC.M4.P7.bc_incl, "G"),
  (`Risch.AlgC.M4.P7.classPShape_curveMap, "G"),
  (`Risch.AlgC.M4.P7.irreducible_curveMap, "G"),
  (`Risch.AlgC.M4.P7.relMap_aeval, "G"),
  (`Risch.AlgC.M4.P7.relMap_polyMap, "G"),
  (`Risch.AlgC.M4.P7.smoothProjP_curveMap, "G"),
  (`Risch.AlgC.M4.P7.toPoly_curveMapQ, "G"),
  (`Risch.AlgC.M4.P7.topF_curveMap, "G"),
  (`Risch.AlgC.M4.P7.topSep_curveMap, "G"),
  (`Risch.AlgC.M4.P7.torsion_iff_red_P_div, "σ"),
  (`Risch.AlgC.M4.P7.primeP_spec, "σ"),
  (`Risch.AlgC.M4.P7.coprime_of_root_ne, "G"),
  (`Risch.AlgC.M4.P7.dvd_of_common_root, "G"),
  (`Risch.AlgC.M4.P7.witK, "σ"),
  (`Risch.AlgC.M4.P7.int_atInf, "σ"),
  (`Risch.AlgC.M4.P7.int_csC, "σ"),
  (`Risch.AlgC.M4.P7.ne_zero_of_pUnitK, "σ"),
  (`Risch.AlgC.M4.P7.primeTests_sound, "σ"),
  (`Risch.AlgC.M4.P7.redPolyσ_topF, "σ"),
  (`Risch.AlgC.M4.P7.sepTest_sound, "σ"),
  (`Risch.AlgC.M4.P7.copTest_coprime, "σ"),
  (`Risch.AlgC.M4.P7.polyIntK_pCK, "σ"),
  (`Risch.AlgC.M4.P7.polyIntK_pXK, "σ"),
  (`Risch.AlgC.M4.P7.redPoly_fibre, "σ"),
  (`Risch.AlgC.M4.P7.redPolyσ_Cσ, "σ"),
  (`Risch.AlgC.M4.P7.divTest_sound, "σ"),
  (`Risch.AlgC.M4.P7.int_dXL, "σ"),
  (`Risch.AlgC.M4.P7.int_derivative, "σ"),
  (`Risch.AlgC.M4.P7.int_iterate_derivative, "σ"),
  (`Risch.AlgC.M4.P7.norm_natCast_add_one, "σ"),
  (`Risch.AlgC.M4.P7.ptTest_sound, "σ"),
  (`Risch.AlgC.M4.P7.redBivσ_dXL, "σ"),
  (`Risch.AlgC.M4.P7.redBivσ_derivative, "σ"),
  (`Risch.AlgC.M4.P7.redBivσ_iterate_derivative, "σ"),
  (`Risch.AlgC.M4.P7.redPoly_eval_lift, "σ"),
  (`Risch.AlgC.M4.P7.red_evalPtK, "σ"),
  (`Risch.AlgC.M4.P7.copTest_sound, "σ"),
  (`Risch.AlgC.M4.P7.eval₂_evalPtK, "G"),
  (`Risch.AlgC.M4.P7.redDivσP_nonneg, "σ"),
  (`Risch.AlgC.M4.P7.torsion_iff_red_P, "σ"),
  (`Risch.AlgC.M4.P7.degK3_redDivσP_eq, "σ"),
  (`Risch.AlgC.M4.P7.degP_principal, "σ"),
  (`Risch.AlgC.M4.P7.redDivσP_add, "σ"),
  (`Risch.AlgC.M4.P7.redDivσP_nsmul, "σ"),
  (`Risch.AlgC.M4.P7.redDivσP_single_placeAt, "σ"),
  (`Risch.AlgC.M4.P7.redDivσP_sub, "σ"),
  (`Risch.AlgC.M4.P7.redDivσP_zsmul, "σ"),
  (`Risch.AlgC.M4.P7.checkI_of_redDiv, "σ"),
  (`Risch.AlgC.M4.P7.degK3_redDivσP_aff, "σ"),
  (`Risch.AlgC.M4.P7.pt_red_of_redDiv, "σ"),
  (`Risch.AlgC.M4.P7.checkI_of_roots, "σ"),
  (`Risch.AlgC.M4.P7.exists_hom_of_root, "G"),
  (`Risch.AlgC.M4.P7.zmodK_res, "σ"),
  (`Risch.AlgC.M4.P7.redBivσ_Fst', "σ"),
  (`Risch.AlgC.M4.P7.smoothCp_atInf, "σ"),
  (`Risch.AlgC.M4.P7.smoothProjP_𝕂, "σ"),
  (`Risch.AlgC.M4.P7.linEqP_redDivσP, "σ"),
  (`Risch.AlgC.M4.P7.ptsRedσP_apply', "σ"),
  (`Risch.AlgC.M4.P7.sum_vOf_eq_redDiv, "σ"),
  (`Risch.AlgC.M4.P7.bivσ_sh, "σ"),
  (`Risch.AlgC.M4.P7.redDivσP_apply', "σ"),
  (`Risch.AlgC.M4.P7.vecOf_bivσ_C_red, "σ"),
  (`Risch.AlgC.M4.P7.vecOf_bivσ_psi, "σ"),
  (`Risch.AlgC.M4.P7.C_int, "σ"),
  (`Risch.AlgC.M4.P7.toZp_ne_zero, "σ"),
  (`Risch.AlgC.M4.P7.bivOfVec_int, "σ"),
  (`Risch.AlgC.M4.P7.vecOf_bivσ_C_psi, "σ"),
  (`Risch.AlgC.M4.P7.vecOf_bivσ_red, "σ"),
  (`Risch.AlgC.M4.P7.coeff_redBivσ', "σ"),
  (`Risch.AlgC.M4.P7.bivOfVec_mapG, "G"),
  (`Risch.AlgC.M4.P7.vStar_map, "G"),
  (`Risch.AlgC.M4.P7.order_map_inj, "G"),
  (`Risch.AlgC.M4.P7.ordP_map, "G"),
  (`Risch.AlgC.M4.P7.evKσ_map, "G"),
  (`Risch.AlgC.M4.P7.overPlσP_algHom_iff, "G"),
  (`Risch.AlgC.M4.P7.finite_overτ, "G"),
  (`Risch.AlgC.M4.P7.evalAt_algHom, "G"),
  (`Risch.AlgC.M4.P7.evKσ_algHom, "G"),
  (`Risch.AlgC.M4.P7.exists_place_of_pt, "G"),
  (`Risch.AlgC.M4.P7.liftDivP_apply_none, "G"),
  (`Risch.AlgC.M4.P7.liftDivP_apply_over, "G"),
  (`Risch.AlgC.M4.P7.ptsP_apply, "G"),
  (`Risch.AlgC.M4.P7.degK3_ptsP, "G"),
  (`Risch.AlgC.M4.P7.liftDivP_smul_single, "G"),
  (`Risch.AlgC.M4.P7.liftDivP_sub, "G"),
  (`Risch.AlgC.M4.P7.liftDivP_neg, "G"),
  (`Risch.AlgC.M4.P7.liftDivP_add, "G"),
  (`Risch.AlgC.M4.FactorLift.liftMany, "G"),
  (`Risch.AlgC.M4.FactorLift.mem_IX_one_iff, "G"),
  (`Risch.AlgC.M4.Fst_map, "G"),
  (`Risch.AlgC.M4.PB.fold_eval, "G"),
  (`Risch.AlgC.M4.PB.minor_eval, "G"),
  (`Risch.AlgC.M4.PB.rowAt_eq, "G"),
  (`Risch.AlgC.M4.dXL_map, "G"),
  (`Risch.AlgC.M4.dXL_map_alg, "G"),
  (`Risch.AlgC.M4.dXR_map, "G"),
  (`Risch.AlgC.M4.evR_map, "G"),
  (`Risch.AlgC.M4.evalAt_map, "G"),
  (`Risch.AlgC.M4.evalAt_map_alg, "G"),
  (`Risch.AlgC.M4.evalAt_map_fibre, "G"),
  (`Risch.AlgC.M4.evalAt_map_hom, "G"),
  (`Risch.AlgC.M4.eval₂_shPoly, "G"),
  (`Risch.AlgC.M4.hom_psiD_eq, "G"),
  (`Risch.AlgC.M4.iota0_algebraMap, "G"),
  (`Risch.AlgC.M4.iota0_comp, "G"),
  (`Risch.AlgC.M4.isIntegral_snd, "G"),
  (`Risch.AlgC.M4.map_evalSerL, "G"),
  (`Risch.AlgC.M4.map_inv_of_cc, "G"),
  (`Risch.AlgC.M4.recentre_ringHom, "G"),
  (`Risch.AlgC.M4.shPoly_eq_coe, "G"),
  (`Risch.AlgC.M4.shPoly_ne_zero, "G"),
  (`Risch.AlgC.M4.sheetL_algebraMap, "G"),
  (`Risch.AlgC.M4.sheetL_const, "G"),
  (`Risch.AlgC.M4.sheetL_poly, "G"),
  (`Risch.AlgC.M4.sheetL_toFFK, "G"),
  (`Risch.AlgC.M4.sheetL_xF, "G"),
  (`Risch.AlgC.M4.sheetL_yF, "G"),
  (`Risch.AlgC.M4.smoothProjP_of_map, "G"),
  (`Risch.AlgC.M4.subTopF_map, "G"),
  (`Risch.AlgC.M4.topF_map, "G"),
  (`Risch.AlgC.M4.val_eq_pow, "G"),
  (`Risch.AlgC.M4.val_pi_eq, "G"),
  -- X: the agreement stated: hom_eq_of_pt/overPlC_of_hom take hK (h agrees with embC σ on K); lemma4_main/_trace
  -- take hι₀ (each ι agrees with ι₀ on RatFunc K)
  (`Risch.AlgC.M4.hom_eq_of_pt, "X"),
  (`Risch.AlgC.M4.lemma4_main, "X"),
  (`Risch.AlgC.M4.lemma4_trace, "X"),
  (`Risch.AlgC.M4.overPlC_of_hom, "X"),
  -- A∃: the promised h is stated to agree with embC σ on K (as M3's inf_val_baseChange)
  (`Risch.AlgC.M4.exists_hom_of_overPlC, "A∃"),
  -- (P2's I7, 2026-12-09: the promised residue equivalence is a K-algebra map, as K0-H13's exists_resFieldK)
  (`Risch.AlgC.M4.P2.exists_resEquiv, "A∃"),
  -- ADR 0060 S6a (2026-12-06/07): the K1 texts, the run's body and its residue-free and rational paths; PROPOSED.
  -- Each row copies its milestone 1/2 counterpart's class: G = a realization's [Algebra Ck L] (as M2's listed
  -- counterparts, e.g. solveRest2_holds, ratBranchB2_holds, remTail_holds, ratPart2_sound, and as §11ap's
  -- bound_gcertOf3 for milestone 1's unscanned ones: trager_super, logTerm_eval, upper_sol_deriv, notElem_upper,
  -- notElem_prinNone, eval_antiderOf, eval_bAElt, gVal_toUpper, elementary_iff_upper/_of_residueFree, res_upper_rat);
  -- σ = hint_sepRed_of_checkNF's class (the K1 text and its any-field core)
  (`Risch.AlgC.M1.bound_gcertOf3S, "G"),
  (`Risch.AlgC.M1.elementary_iff_of_residueFree3, "G"),
  (`Risch.AlgC.M1.elementary_iff_upper3, "G"),
  (`Risch.AlgC.M1.linOf_iff₀3S, "G"),
  (`Risch.AlgC.M1.res_upper_rat3, "G"),
  (`Risch.AlgC.M1.trager_super3, "G"),
  (`Risch.AlgC.M2.block_terms_B, "G"),
  (`Risch.AlgC.M2.eVal_bReduce_E, "G"),
  (`Risch.AlgC.M2.eVal_foldl_bsub_B, "G"),
  (`Risch.AlgC.M2.eVal_ratB_B, "G"),
  (`Risch.AlgC.M2.evZ_dxZ_E, "G"),
  (`Risch.AlgC.M2.evZ_mem_B, "G"),
  (`Risch.AlgC.M2.gVal_remBlocks3, "G"),
  (`Risch.AlgC.M2.gVal_remBlocks_B, "G"),
  (`Risch.AlgC.M2.gVal_remIn_bReduce_E, "G"),
  (`Risch.AlgC.M2.ldTr_val_B, "G"),
  (`Risch.AlgC.M2.nT_pow_deriv_B, "G"),
  (`Risch.AlgC.M2.ratLd2_val3, "G"),
  (`Risch.AlgC.M2.ratLd2_val_E, "G"),
  (`Risch.AlgC.M2.ratPart2_sound3, "G"),
  (`Risch.AlgC.M2.ratPart2_sound_E, "G"),
  (`Risch.AlgC.M2.vx_nT_ne_B, "G"),
  (`Risch.AlgC.M2.yDer_val_B, "G"),
  (`Risch.AlgC.M2.yNorm_mul_B, "G"),
  (`Risch.AlgC.M2.yNorm_ne_B, "G"),
  (`Risch.AlgC.M2.yVal_mulVec_B, "G"),
  (`Risch.AlgC.M2.yVal_yConst_B, "G"),
  (`Risch.AlgC.M2.yVal_yCoords_B, "G"),
  (`Risch.AlgC.M2.y_pow_vx_B, "G"),
  (`Risch.AlgC.M3.blockVal_ratTail3, "G"),
  (`Risch.AlgC.M3.eval_antiderOf_fin0, "G"),
  (`Risch.AlgC.M3.eval_bAElt3, "G"),
  (`Risch.AlgC.M3.gVal_toUpper3, "G"),
  (`Risch.AlgC.M3.integrateK1_rat_holds, "G"),
  (`Risch.AlgC.M3.integrateK1_zero_holds, "G"),
  (`Risch.AlgC.M3.logTerm_eval3, "G"),
  (`Risch.AlgC.M3.notElem_of_incons3, "G"),
  (`Risch.AlgC.M3.notElem_prinNone3, "G"),
  (`Risch.AlgC.M3.principal_descent3', "G"),
  (`Risch.AlgC.M3.ratBranch3_holds, "G"),
  (`Risch.AlgC.M3.rb_block_ne3, "G"),  -- S6b; class of M2's rb_block_ne
  (`Risch.AlgC.M3.rbPrime3_facts, "G"),  -- S6b; class of rbPrime_facts
  (`Risch.AlgC.M3.upZero3_res, "G"),  -- S6b; class of resZero3_iff_fwd (no direct counterpart; same shape)
  (`Risch.AlgC.M3.trager_super3U, "G"),  -- S6b; class of trager_super3
  (`Risch.AlgC.M3.rb_notPrin_core3, "G"),  -- S6b; class of rb_notPrin_core
  (`Risch.AlgC.M3.rbBranch3_notElem, "G"),  -- S6b; class of rbBranch2_notElem
  (`Risch.AlgC.M3.rb_notPrin_base3, "G"),  -- S6b; class of rb_notPrin_base
  (`Risch.AlgC.M3.rb_notPrin_A3, "G"),  -- S6b; class of rb_notPrin_A
  (`Risch.AlgC.M3.toRed_upper_eq, "G"),  -- S6b; class of gVal_toUpper3 (no direct counterpart; same shape)
  (`Risch.AlgC.M3.integrateK1_rb_holds, "G"),  -- S6b; class of integrateK1_rat_holds
  (`Risch.AlgC.M3.integrateM3_sound, "G"),  -- S6b; class of integrateM2_sound
  (`Risch.AlgC.M3.upRational3_res, "G"),  -- S6b; class of res_upper_rat3
  (`Risch.AlgC.M3.integrateK1_holds, "G"),  -- S6b; class of integrateK1_rat_holds
  (`Risch.AlgC.M3.exists_checkedK'_divBCK3, "σ"),  -- S6b; class of exists_checkedK'_divBCK
  (`Risch.AlgC.M3.rbBranch3_integral, "G"),  -- S6b; class of rbBranch2_integral
  (`Risch.AlgC.M3.rb_hu_core3, "G"),  -- S6b; class of rb_hu_core
  (`Risch.AlgC.M3.resDiv_spec3U, "G"),  -- S6b; class of resDiv_spec3
  (`Risch.AlgC.M3.lk_cover3, "X"),  -- S6b; class of lk_cover
  (`Risch.AlgC.M3.ratTail_blocks3, "G"),
  (`Risch.AlgC.M3.remBlocks_d_ne3, "G"),
  (`Risch.AlgC.M3.remTail_holds3, "G"),
  (`Risch.AlgC.M3.remTail_notElem3, "G"),
  (`Risch.AlgC.M3.solveRest3_holds, "G"),
  (`Risch.AlgC.M3.solveRest3_notElem_zero, "G"),
  (`Risch.AlgC.M3.upper_sol_deriv3, "G"),
  (`Risch.AlgC.M2.hint_sepRed_of_checkNF3, "σ"),
  (`Risch.AlgC.M2.hint_sepRed_of_checkNF_K, "σ"),
  -- ADR 0060 S5b2 (2026-12-05): gcertOf3's band semantics (GCertG1Sem); E = through an expansion
  (`Risch.AlgC.M3.ord_of_memInfQ, "E"),
  (`Risch.AlgC.M3.memInf_iff_ord, "E"),
  -- ADR 0060 S5b2 (2026-12-06): gcertOf3's progress (GCertG1Prog), the converse of band_rows_zero_inf; PROPOSED
  (`Risch.AlgC.M3.band_rows_inf_rev, "E"),
  -- ADR 0060 S5b2 (2026-12-06): gcertOf3's texts (GCertG1Bound, GCertG1DInf); G = a realization's [Algebra Ck L]
  -- (as milestone 1's bound_gcertOf / linOf_iff₀ and GI's Q_decomp / z_mem_LSpace); E = through an expansion; PROPOSED
  (`Risch.AlgC.M1.bound_gcertOf3, "G"),
  (`Risch.AlgC.M1.linOf_iff₀3, "G"),
  (`Risch.GCInt.GReal.Q_decomp0, "G"),
  (`Risch.GCInt.GReal.z_mem_LSpace0, "G"),
  (`Risch.AlgC.M3.isExp_infW3_mono, "E"),
  -- ADR 0060 S5b1 (2026-12-05): ordRedK_complete3 (OrdGeoC3, OrdInfC3, OrdComplete3); σ = the milestone 2
  -- counterpart's class (unram_ptK, musep_redK, ram_ptK, dom_affK, redDiv_at_redK, solvable_of_linEqK,
  -- ordRedK_complete(_core)) or kind 1 through redDivσ3 as inf_red_match (inf_red_at, musep_inf3)
  (`Risch.AlgC.M3.redDiv_at_redK3, "σ"),
  (`Risch.AlgC.M3.unram_ptK3, "σ"),
  (`Risch.AlgC.M3.musep_redK3, "σ"),
  (`Risch.AlgC.M3.ram_ptK3, "σ"),
  (`Risch.AlgC.M3.dom_affK3, "σ"),
  (`Risch.AlgC.M3.inf_red_at, "σ"),
  (`Risch.AlgC.M3.musep_inf3, "σ"),
  (`Risch.AlgC.M3.solvable_of_linEqK3, "σ"),
  (`Risch.AlgC.M3.ordRedK_complete3_core, "σ"),
  (`Risch.AlgC.M2.ordRedK_complete3, "σ"),
  -- ADR 0060 S5b1 (2026-12-05): E-S4 over K on K1 (OrdFrobK3); σ = the milestone 2 counterpart's class
  -- (redDiv_frob_ofK, redDiv_alg_ofK, ptsRed_witnessed_ofσ, ptsRed_inrσ, redDiv_applyσ)
  (`Risch.AlgC.M3.ptsRedσ3_inl_eq, "σ"),
  (`Risch.AlgC.M3.redDivσ3_inl, "σ"),
  (`Risch.AlgC.M3.ptsRedσ3_inl_inr, "σ"),
  (`Risch.AlgC.M3.ptsRedσ3_inr, "σ"),
  (`Risch.AlgC.M3.redDiv_frob_ofK3, "σ"),
  (`Risch.AlgC.M3.redDiv_alg_ofK3, "σ"),
  -- ADR 0060 S5b1 (2026-12-05): the order bound on K1 (OrdBound3); G = generic in `algebraMap (ZMod p) K`
  (`Risch.AlgC.M3.ratK3_of_frob, "G"),
  (`Risch.AlgC.M3.frobPt3_iterate_inr, "G"),
  (`Risch.AlgC.M3.iterate_frob3_stable, "G"),
  (`Risch.AlgC.M3.mem_rtInf, "G"),
  (`Risch.AlgC.M3.aInf_apply, "G"),
  (`Risch.AlgC.M3.degK3_aInf, "G"),
  (`Risch.AlgC.M3.infR_eq_map, "G"),
  (`Risch.AlgC.M3.mem_rtInf_frob, "G"),
  (`Risch.AlgC.M3.aInf_frob, "G"),
  (`Risch.AlgC.M3.rtInf_card_pos, "G"),
  (`Risch.AlgC.M3.rtInf_card_le, "G"),
  (`Risch.AlgC.M3.torsion_of_frob_count3, "G"),
  (`Risch.AlgC.M3.card_codes3, "G"),
  (`Risch.AlgC.M3.mem_codes3, "G"),
  (`Risch.AlgC.M3.ordFuel3_bound, "G"),
  -- ADR 0060 S5a (2026-12-05): σ = the milestone 2 counterpart's class (ordRedK_sound, redDiv_at_redK, hge_*K,
  -- redDiv_offK, overPl_atMostOneσ, single_ramK, e_eq_one_unramK, sum_deg_mu_eq_cardK, polyIntK_of_boundNF,
  -- overInf_iff_qW) or kind 1 through redDivσ3 (inf_red_match); E = through an expansion; G = generic in the map
  -- or a realization's (σ₀ with `R.Realizes σ₀`)
  (`Risch.AlgC.M2.ordRedK_sound3, "σ"),
  (`Risch.AlgC.M3.ordRedK_sound3_core, "σ"),
  (`Risch.AlgC.M3.redDiv_at_red3, "σ"),
  (`Risch.AlgC.M3.hge_fib3, "σ"),
  (`Risch.AlgC.M3.hge_inf3, "σ"),
  (`Risch.AlgC.M3.hge_off3, "σ"),
  (`Risch.AlgC.M3.redDiv_off3, "σ"),
  (`Risch.AlgC.M3.overPl_atMostOne_inlσ, "σ"),
  (`Risch.AlgC.M3.single_ram3, "σ"),
  (`Risch.AlgC.M3.e_eq_one_unram3, "σ"),
  (`Risch.AlgC.M3.sum_deg_mu_eq_card3, "σ"),
  (`Risch.AlgC.M3.polyIntK_of_boundNF3, "σ"),
  (`Risch.AlgC.M3.overInf_iff_theta, "σ"),
  (`Risch.AlgC.M3.inf_red_match, "σ"),
  (`Risch.AlgC.M3.hint_of_val, "E"),
  (`Risch.AlgC.M3.resW_z0, "E"),
  (`Risch.AlgC.M3.wi_e_eq, "E"),
  (`Risch.AlgC.M3.infG_facts, "G"),
  (`Risch.AlgC.M3.oEv_thetaBar, "G"),
  (`Risch.AlgC.M3.infR_red_separable, "G"),
  (`Risch.AlgC.M3.infR_red_nodup, "G"),
  (`Risch.AlgC.M3.redPoly_leadingCoeff_ne_zero, "G"),
  (`Risch.AlgC.M3.auxBranch_spec, "G"),
  (`Risch.AlgC.M3.coeff_kSer, "G"),
  (`Risch.AlgC.M3.coeff_zero_eval₂, "G"),
  (`Risch.AlgC.M3.evK_C, "G"),
  (`Risch.AlgC.M3.evK_apply, "G"),
  (`Risch.AlgC.M3.ev_eq_zero_iff_root, "G"),
  (`Risch.AlgC.M3.kInv_spec, "G"),
  (`Risch.AlgC.M3.kMul_spec, "G"),
  (`Risch.AlgC.M3.kPow_spec, "G"),
  (`Risch.AlgC.M3.map_combUK, "G"),
  (`Risch.AlgC.M3.reverse_map_inj, "G"),
  (`Risch.AlgC.M3.rows_iff_ordK3, "G"),
  (`Risch.AlgC.M3.serInf_spec, "G"),
  (`Risch.AlgC.M3.φ_modByMonicK, "G"),
  -- ADR 0060 S4 (Risch/AlgC/M3/; PROPOSED, for the lead's sign-off with the gate). A row takes its milestone 2
  -- counterpart's class where one exists (`…3`, `…3_core`, `…_d1` of a listed theorem); otherwise: G (generic in the map,
  -- or a realization's/ℚ's Algebra instance: the S4d transports, the Laurent and polynomial map lemmas, holo*), σ (kind 1:
  -- a σ : K →+* Ck or the service's σ₀, through OverPlσ3/branchEmb), A (as their counterparts liftDiv_ratKK, liftDiv_algK,
  -- overPl_conj_iffK), E (an expansion ε: the q_w/resW lemmas), X (agreement stated: place_of_hom's hψ, the transports'
  -- hx/hy, rk_*'s RelMapK), A∃ (inf_val_baseChange's promised ιF, stated K-linear on constants)
  (`Risch.AlgC.M1.cl_fin3, "G"),
  (`Risch.AlgC.M1.cl_inf3, "G"),
  (`Risch.AlgC.M1.dplace_of_emb3, "G"),
  (`Risch.AlgC.M1.dplace_over3, "G"),
  (`Risch.AlgC.M1.exists_theta_eq3, "G"),
  (`Risch.AlgC.M1.integral_of_orders3, "G"),
  (`Risch.AlgC.M1.powB_integral_Ck3, "G"),
  (`Risch.AlgC.M1.principal_descent3, "G"),
  (`Risch.AlgC.M2.redEq_baseChange3, "σ"),
  (`Risch.AlgC.M2.redEq_baseChangeK3, "σ"),
  (`Risch.AlgC.M2.torsion_iff_red_bK3, "σ"),
  (`Risch.AlgC.M3.aeval_inst, "G"),
  (`Risch.AlgC.M3.b3_fin3, "σ"),
  (`Risch.AlgC.M3.b3_fin_sets3, "σ"),
  (`Risch.AlgC.M3.b3_inf3, "σ"),
  (`Risch.AlgC.M3.b3_redDivσ3_divBC, "σ"),
  (`Risch.AlgC.M3.branchEmb_C, "σ"),
  (`Risch.AlgC.M3.branchEmb_poly, "σ"),
  (`Risch.AlgC.M3.branchEmb_x, "σ"),
  (`Risch.AlgC.M3.branchEmb_y, "σ"),
  (`Risch.AlgC.M3.branch_at_root, "σ"),
  (`Risch.AlgC.M3.branch_overPl, "σ"),
  (`Risch.AlgC.M3.branch_overPl_exists, "σ"),
  (`Risch.AlgC.M3.branch_place, "σ"),
  (`Risch.AlgC.M3.class_cost, "G"),
  (`Risch.AlgC.M3.coeff0_eval₂, "G"),
  (`Risch.AlgC.M3.curve_transport, "X"),
  (`Risch.AlgC.M3.degK3_liftDiv_nonnegσ, "σ"),
  (`Risch.AlgC.M3.degK3_ptsRedσ3, "σ"),
  (`Risch.AlgC.M3.degK3_redDivσ3, "σ"),
  (`Risch.AlgC.M3.descent_transport, "X"),
  (`Risch.AlgC.M3.exists_clear_poles3, "step 4"),
  (`Risch.AlgC.M3.exists_cond_inf, "G"),
  (`Risch.AlgC.M3.exists_mem_LSpaceσ3, "σ"),
  (`Risch.AlgC.M3.exists_overPlσ3, "σ"),
  (`Risch.AlgC.M3.exists_over_inr, "σ"),
  (`Risch.AlgC.M3.exists_over_of_liftDivσ3, "σ"),
  (`Risch.AlgC.M3.extN_map, "G"),
  (`Risch.AlgC.M3.holo3_holomorphic, "G"),
  (`Risch.AlgC.M3.holo_order, "G"),
  (`Risch.AlgC.M3.infDatumK1_R_map, "G"),
  (`Risch.AlgC.M3.infPlace_finite3, "σ"),
  (`Risch.AlgC.M3.inf_val_baseChange, "A∃"),
  (`Risch.AlgC.M3.liftDivσ3_add, "σ"),
  (`Risch.AlgC.M3.liftDivσ3_alg, "A"),
  (`Risch.AlgC.M3.liftDivσ3_apply, "σ"),
  (`Risch.AlgC.M3.liftDivσ3_not_over, "σ"),
  (`Risch.AlgC.M3.liftDivσ3_onCurve, "σ"),
  (`Risch.AlgC.M3.liftDivσ3_over, "σ"),
  (`Risch.AlgC.M3.liftDivσ3_ratK3, "A"),
  (`Risch.AlgC.M3.liftDivσ3_single, "σ"),
  (`Risch.AlgC.M3.liftDivσ3_zsmul, "σ"),
  (`Risch.AlgC.M3.log_val_x_listed, "σ"),
  (`Risch.AlgC.M3.log_val_x_of_over, "σ"),
  (`Risch.AlgC.M3.lres_eval₂, "G"),
  (`Risch.AlgC.M3.mapL_C, "G"),
  (`Risch.AlgC.M3.mapL_coeff, "G"),
  (`Risch.AlgC.M3.mapL_eval₂, "G"),
  (`Risch.AlgC.M3.mapL_injective, "G"),
  (`Risch.AlgC.M3.mapL_ofPS, "G"),
  (`Risch.AlgC.M3.mapL_single, "G"),
  (`Risch.AlgC.M3.mem_iff_qW_dvd, "E"),
  (`Risch.AlgC.M3.ncard_overPlσ3_inl, "σ"),
  (`Risch.AlgC.M3.nrmK_toKKσ_ne_zero, "σ"),
  (`Risch.AlgC.M3.one_le_degK3_ptsKσ3, "σ"),
  (`Risch.AlgC.M3.ordK3_bridge_inf_gen, "σ"),
  (`Risch.AlgC.M3.ordZ3_bridge, "σ"),
  (`Risch.AlgC.M3.overInf_iff_minpoly, "σ"),
  (`Risch.AlgC.M3.overInf_iff_qW, "σ"),
  (`Risch.AlgC.M3.overPl3_atMostOneσ, "σ"),
  (`Risch.AlgC.M3.overPl3_finiteσ, "σ"),
  (`Risch.AlgC.M3.overPl3_onCurveσ, "σ"),
  (`Risch.AlgC.M3.overPlσ3_card_inf, "σ"),
  (`Risch.AlgC.M3.overPlσ3_inl_iff, "σ"),
  (`Risch.AlgC.M3.overPlσ3_inr_conj_iff, "A"),
  (`Risch.AlgC.M3.over_inr_exists, "σ"),
  (`Risch.AlgC.M3.over_inr_unique, "σ"),
  (`Risch.AlgC.M3.pieceK_map, "G"),
  (`Risch.AlgC.M3.placeW_eq_of_val, "E"),
  (`Risch.AlgC.M3.place_of_hom, "X"),
  (`Risch.AlgC.M3.pnBlk_map, "G"),
  (`Risch.AlgC.M3.pnC_eval, "G"),
  (`Risch.AlgC.M3.pnC_map, "G"),
  (`Risch.AlgC.M3.pnNorm_map, "G"),
  (`Risch.AlgC.M3.pnRem_map, "G"),
  (`Risch.AlgC.M3.pn_eval, "G"),
  (`Risch.AlgC.M3.ptsKσ3_apply, "σ"),
  (`Risch.AlgC.M3.qW_irreducible, "E"),
  (`Risch.AlgC.M3.qW_monic, "E"),
  (`Risch.AlgC.M3.qW_natDegree_le, "E"),
  (`Risch.AlgC.M3.ratK_affDiv, "G"),
  (`Risch.AlgC.M3.resW_aeval, "E"),
  (`Risch.AlgC.M3.reverse_map_of_natDegree, "G"),
  (`Risch.AlgC.M3.rk_aeval_z0, "X"),
  (`Risch.AlgC.M3.rk_inf3, "σ"),
  (`Risch.AlgC.M3.rk_place3, "σ"),
  (`Risch.AlgC.M3.rk_redDivσ3, "σ"),
  (`Risch.AlgC.M3.rk_z0, "X"),
  (`Risch.G5.K.checkK5_sound3, "σ"),
  (`Risch.G5.K.degK3_liftDiv_eq_of_principal, "σ"),
  (`Risch.G5.K.degK3_liftDiv_eq_redDiv, "σ"),
  (`Risch.G5.K.degK3_ptsK_eq, "σ"),
  (`Risch.G5.K.ds1_normsσ_d1, "σ"),
  (`Risch.G5.K.eq_dA_of_linEqσ3, "σ"),
  (`Risch.G5.K.eq_zero_of_degK3_redDiv, "σ"),
  (`Risch.G5.K.exists_cert3, "σ"),
  (`Risch.G5.K.exists_ptsRed_neσ3, "σ"),
  (`Risch.G5.K.exists_ratPlaceσ3, "σ"),
  (`Risch.G5.K.exists_simple_root_Kσ_d1, "σ"),
  (`Risch.G5.K.exists_simple_root_redσ3, "σ"),
  (`Risch.G5.K.exists_simple_root_redσ_d1, "σ"),
  (`Risch.G5.K.kprime5_ofR3, "σ"),
  (`Risch.G5.K.lemmaS5_ofσ3, "σ"),
  (`Risch.G5.K.liftDivσ3_sub, "σ"),
  (`Risch.G5.K.linEqK_redDivσ3, "σ"),
  (`Risch.G5.K.linEqK_redDivσ3_core, "σ"),
  (`Risch.G5.K.nontorsion_redσ3, "σ"),
  (`Risch.G5.K.nontorsion_redσ3_core, "σ"),
  (`Risch.G5.K.norm_lc_toKKσ, "σ"),
  (`Risch.G5.K.ordK_bridge_finσ3, "σ"),
  (`Risch.G5.K.ordK_bridge_infσ3, "σ"),
  (`Risch.G5.K.ordK_bridgeσ3, "σ"),
  (`Risch.G5.K.overPl_rat_eqσ3, "σ"),
  (`Risch.G5.K.overPl_uniqueσ3, "σ"),
  (`Risch.G5.K.ptsRed3_nonneg, "σ"),
  (`Risch.G5.K.ptsRed_applyσ3, "σ"),
  (`Risch.G5.K.ptsRed_onCurveσ3, "σ"),
  (`Risch.G5.K.redDiv_applyσ3, "σ"),
  (`Risch.G5.K.redDiv_deg_of3, "σ"),
  (`Risch.G5.K.redDiv_singleσ3, "σ"),
  (`Risch.G5.K.redDivσ3_add, "σ"),
  (`Risch.G5.K.redDivσ3_nonneg, "σ"),
  (`Risch.G5.K.redDivσ3_nsmul, "σ"),
  (`Risch.G5.K.redDivσ3_zsmul, "σ"),
  (`Risch.G5.K.redPt3_eq_of_redDiv, "σ"),
  (`Risch.G5.K.redPt3_onCurveσ, "σ"),
  (`Risch.G5.K.red_principalσ3, "σ"),
  (`Risch.G5.K.red_principalσ3_core, "σ"),
  (`Risch.G5.K.res_sheetσ3, "σ"),
  (`Risch.G5.K.specialization_branchσ_d1, "σ"),
  (`Risch.G5.K.specialization_cases3, "σ"),
  (`Risch.G5.K.specialization_inf3, "σ"),
  (`Risch.G5.K.specialization_nonbranchσ_d1, "σ"),
  (`Risch.G5.riemann_core3, "step 4"),
  -- ADR 0060 S3, second half (Risch/AlgC/M3/; PROPOSED, for the lead's sign-off with the gate): G (a
  -- realization's [Algebra Ck L]); E (an expansion ε : FF C →+* Ck⸨t⸩ of a witnessed place, as GC's fibre lemmas)
  (`Risch.AlgC.M1.coord_poly3, "G"),
  (`Risch.AlgC.M1.exists_theta_eq_of, "G"),
  (`Risch.AlgC.M1.fibre_V_sum_of, "G"),
  (`Risch.AlgC.M1.res_listed_gen_of, "G"),
  (`Risch.AlgC.M2.cl_finK3, "G"),
  (`Risch.AlgC.M2.cl_infK3, "G"),
  (`Risch.AlgC.M2.dplace_of_embK3, "G"),
  (`Risch.AlgC.M2.dplace_surjK3, "G"),
  (`Risch.AlgC.M2.logBlocks_res3, "G"),
  (`Risch.AlgC.M2.resDivNF_spec3, "G"),
  (`Risch.AlgC.M2.res_resDivNFU3, "G"),
  (`Risch.AlgC.M2.res_zero_unlisted_of, "G"),
  (`Risch.AlgC.M2.sigma_fibre_traces_of, "G"),
  (`Risch.AlgC.M2.torsion_of_elementary3, "G"),
  (`Risch.AlgC.M2.trager_span3, "G"),
  (`Risch.AlgC.M3.cl_infK3_gen, "G"),
  (`Risch.AlgC.M3.coeff_class_inf, "G"),
  (`Risch.AlgC.M3.const_of_noPoles3, "G"),
  (`Risch.AlgC.M3.coord_noPole_ram3, "G"),
  (`Risch.AlgC.M3.coord_noPole_unram3, "G"),
  (`Risch.AlgC.M3.dplace_of_embK_inf3, "G"),
  (`Risch.AlgC.M3.dplace_of_pt3, "G"),
  (`Risch.AlgC.M3.exists_dplace_inf3', "G"),
  (`Risch.AlgC.M3.exists_embed_inf, "E"),
  (`Risch.AlgC.M3.expandK_algebraMap, "G"),
  (`Risch.AlgC.M3.infK_trace_factor, "G"),
  (`Risch.AlgC.M3.infK_witness_vals, "E"),
  (`Risch.AlgC.M3.mem_iff_coeff0, "G"),
  (`Risch.AlgC.M3.orderTop_nonneg_of_integral, "G"),
  (`Risch.AlgC.M3.phi_aeval, "G"),
  (`Risch.AlgC.M3.principal_descentK_core3, "G"),
  (`Risch.AlgC.M3.readInf_apply, "G"),
  (`Risch.AlgC.M3.res_isAlgebraic3, "G"),
  (`Risch.AlgC.M3.res_resDivNFU3', "G"),
  (`Risch.AlgC.M3.res_resDivNFU3'_inf, "G"),
  (`Risch.AlgC.M3.ringHom_eq_of_u, "G"),
  (`Risch.AlgC.M3.ringHom_poly, "G"),
  (`Risch.AlgC.M3.term_eq, "G"),
  (`Risch.AlgC.M1.resDiv_forall3, "G"),
  (`Risch.AlgC.M1.resDiv_spec3, "G"),
  (`Risch.AlgC.M3.res_inf_listed3, "G"),
  (`Risch.AlgC.M3.phi_embR_eval₂, "G"),
  (`Risch.AlgC.M1.fibreOf_places3, "E"),
  (`Risch.AlgC.M3.inf_witness_vals, "E"),
  -- ADR 0060 S3 (Risch/AlgC/M3/; PROPOSED, for the lead's sign-off with the gate): G (a realization's
  -- [Algebra Ck L] only, as S1+S1b's rows; resZero3_iff, resRational3_iff's directions as _fwd/_bwd, whose realization is explicit)
  (`Risch.AlgC.AlgReal.deg3, "G"),
  (`Risch.AlgC.M3.exists_dplace_inf3, "G"),
  (`Risch.AlgC.M3.infV_facts, "G"),
  (`Risch.AlgC.M3.rInf_spec, "G"),
  (`Risch.AlgC.M3.res_g0_inf_rat, "G"),
  (`Risch.AlgC.M3.res_g0_zero3, "G"),
  (`Risch.AlgC.M3.res_inf_em, "G"),
  (`Risch.AlgC.M3.res_inf_eq, "G"),
  (`Risch.AlgC.M3.res_inf_y3, "G"),
  (`Risch.AlgC.M3.res_root3, "G"),
  (`Risch.AlgC.M3.resRational3_iff_bwd, "G"),
  (`Risch.AlgC.M3.resRational3_iff_fwd, "G"),
  (`Risch.AlgC.M3.resZero3_iff_bwd, "G"),
  (`Risch.AlgC.M3.resZero3_iff_fwd, "G"),
  (`Risch.AlgC.M3.y_pow3, "G"),
  (`Risch.AlgC.M3.φ_vx, "G"),
  -- ADR 0060 S1+S1b (Risch/AlgC/M3/; PROPOSED, for the lead's sign-off with the gate): G (a realization's
  -- [Algebra Ck L], or the Algebra instances a realization lemma states to exist, as M2's exists_algReal,
  -- taylorDetR_normal, Realiz.exists_realization), σ (an embedding NF P →+* ℚ_p: existential by Realizes in
  -- the prime specs, as M2's primeOfRB_spec; universally quantified in tdsHyps_compositum3, as M2's
  -- tdsHyps_compositum)
  (`Risch.AlgC.M3.eval_toYE, "G"),
  (`Risch.AlgC.M3.exists_algReal3, "G"),
  (`Risch.AlgC.M3.exists_algRealK1, "G"),
  (`Risch.AlgC.M3.exists_realization3, "G"),
  (`Risch.AlgC.M3.fK_irreducible3, "G"),
  (`Risch.AlgC.M3.gVal_normIn, "G"),
  (`Risch.AlgC.M3.indep_y3, "G"),
  (`Risch.AlgC.M3.kx_eq_kpoly, "G"),
  (`Risch.AlgC.M3.kx_xmulQ, "G"),
  (`Risch.AlgC.M3.mapAns_holds, "G"),
  (`Risch.AlgC.M3.minpoly_y_natDegree3, "G"),
  (`Risch.AlgC.M3.normIn_real, "G"),
  (`Risch.AlgC.M3.normIn_real_inv, "G"),
  (`Risch.AlgC.M3.ratHom_eq, "G"),
  (`Risch.AlgC.M3.toNorm_facts, "G"),
  (`Risch.AlgC.M3.transcendental_x3, "G"),
  (`Risch.AlgC.M3.vx_mem, "G"),
  (`Risch.AlgC.M3.vx_mul, "G"),
  (`Risch.AlgC.M3.vx_ne_zero3, "G"),
  (`Risch.AlgC.M3.vx_pow, "G"),
  (`Risch.AlgC.M2.taylorDetR3_normal, "G"),
  (`Risch.AlgC.M2.primeOfRB_spec3, "σ"),
  (`Risch.AlgC.M2.primeOfRBS_spec3, "σ"),
  (`Risch.AlgC.M2.tdsHyps_compositum3, "σ"),
  -- ADR 0058 part B B4/B5 (RB/; PROPOSED, for the lead's sign-off): G (a realization's [Algebra Ck L], coefficient
  -- maps K →+* K', Algebra instances), X (FF C →+* FF C' with RelMapK or bcMap's agreement), σ (K →+* ℚ_p)
  (`Risch.AlgC.M2.algebraMap_comp_Q, "G"),
  (`Risch.AlgC.M2.atInf_curveMap, "G"),
  (`Risch.AlgC.M2.bcMapInfK_algebraMap, "G"),
  (`Risch.AlgC.M2.bcMapInfK_const, "G"),
  (`Risch.AlgC.M2.bcMapInfK_x, "G"),
  (`Risch.AlgC.M2.bcMapInfK_y, "G"),
  (`Risch.AlgC.M2.bcMapK_algebraMap, "G"),
  (`Risch.AlgC.M2.bcMapK_const, "G"),
  (`Risch.AlgC.M2.bcMapK_unique, "X"),
  (`Risch.AlgC.M2.bcMapK_x, "G"),
  (`Risch.AlgC.M2.bcMapK_y, "G"),
  (`Risch.AlgC.M2.blockVal_pX, "G"),
  (`Risch.AlgC.M2.blockVal_ratTail, "G"),
  (`Risch.AlgC.M2.block_terms, "G"),
  (`Risch.AlgC.M2.coeff_mapRingHomK, "G"),
  (`Risch.AlgC.M2.curve_eq_curveMap, "G"),
  (`Risch.AlgC.M2.dOver_toUpper, "G"),
  (`Risch.AlgC.M2.degOneOfσ_realizes, "σ"),
  (`Risch.AlgC.M2.divBCFunK_eq, "G"),
  (`Risch.AlgC.M2.divBCFunK_mem, "G"),
  (`Risch.AlgC.M2.divBCK_nsmul, "X"),
  (`Risch.AlgC.M2.divBCK_spec, "X"),
  (`Risch.AlgC.M2.dk_comp_bound, "X"),
  (`Risch.AlgC.M2.dk_dvd_base, "G"),
  (`Risch.AlgC.M2.dk_exists_over, "X"),
  (`Risch.AlgC.M2.dk_ff_indep, "X"),
  (`Risch.AlgC.M2.dk_ff_span, "X"),
  (`Risch.AlgC.M2.dk_hli, "X"),
  (`Risch.AlgC.M2.dk_hsp, "X"),
  (`Risch.AlgC.M2.dk_kappa_smul, "G"),
  (`Risch.AlgC.M2.dk_polyCoord_coeff, "G"),
  (`Risch.AlgC.M2.dk_polyCoord_sum, "G"),
  (`Risch.AlgC.M2.dk_polyIntegral, "G"),
  (`Risch.AlgC.M2.dk_principal, "G"),
  (`Risch.AlgC.M2.dk_psi_mk, "X"),
  (`Risch.AlgC.M2.dk_rat_indep, "G"),
  (`Risch.AlgC.M2.dk_rat_span, "G"),
  (`Risch.AlgC.M2.dk_trace_const, "G"),
  (`Risch.AlgC.M2.dk_trace_coord, "G"),
  (`Risch.AlgC.M2.dk_trace_int, "X"),
  (`Risch.AlgC.M2.dk_trace_le, "X"),
  (`Risch.AlgC.M2.eVal_bReduce, "G"),
  (`Risch.AlgC.M2.eVal_foldl_bsub, "G"),
  (`Risch.AlgC.M2.eVal_ratB, "G"),
  (`Risch.AlgC.M2.evZ_C, "G"),
  (`Risch.AlgC.M2.evZ_X, "G"),
  (`Risch.AlgC.M2.evZ_apply, "G"),
  (`Risch.AlgC.M2.evZ_dxZ, "G"),
  (`Risch.AlgC.M2.evZ_eq_sum, "G"),
  (`Risch.AlgC.M2.evZ_eq_sum_lt, "G"),
  (`Risch.AlgC.M2.evZ_mapMatrix_mulMatG, "G"),
  (`Risch.AlgC.M2.evZ_mem, "G"),
  (`Risch.AlgC.M2.evZ_modByMonic, "G"),
  (`Risch.AlgC.M2.evZ_zLift, "G"),
  (`Risch.AlgC.M2.evZ_zLift_root, "G"),
  (`Risch.AlgC.M2.evZ_zqOf, "G"),
  (`Risch.AlgC.M2.eval_aeltOfK, "G"),
  (`Risch.AlgC.M2.eval₂_bcInfK_root, "G"),
  (`Risch.AlgC.M2.eval₂_bcK_root, "G"),
  (`Risch.AlgC.M2.exists_bcMapK, "G"),
  (`Risch.AlgC.M2.exists_checkedK'_divBCK, "σ"),
  (`Risch.AlgC.M2.exists_compositum, "G"),
  (`Risch.AlgC.M2.exists_place_overK, "X"),
  (`Risch.AlgC.M2.exists_underK, "X"),
  (`Risch.AlgC.M2.ffHom_extK, "X"),
  (`Risch.AlgC.M2.finite_liesOverK, "G"),
  (`Risch.AlgC.M2.gVal_ofRem, "G"),
  (`Risch.AlgC.M2.gVal_remBlocks, "G"),
  (`Risch.AlgC.M2.gVal_remIn_bReduce, "G"),
  (`Risch.AlgC.M2.hasElem_sub_blockVal, "G"),
  (`Risch.AlgC.M2.hasElem_sub_blocks, "G"),
  (`Risch.AlgC.M2.infExp_curveMap, "G"),
  (`Risch.AlgC.M2.integrateM2_sound, "G"),
  (`Risch.AlgC.M2.kx_nfRow, "G"),
  (`Risch.AlgC.M2.ldTr_val, "G"),
  (`Risch.AlgC.M2.liesOverK_unique, "G"),
  (`Risch.AlgC.M2.lk_cover, "X"),
  (`Risch.AlgC.M2.logBlocks_res, "G"),
  (`Risch.AlgC.M2.mapRingHom_eq_zero_iffK, "G"),
  (`Risch.AlgC.M2.mapRingHom_nonZeroDivisors_leK, "G"),
  (`Risch.AlgC.M2.nT_pow_deriv, "G"),
  (`Risch.AlgC.M2.natDegree_mapRingHomK, "G"),
  (`Risch.AlgC.M2.notElem_of_upper, "G"),
  (`Risch.AlgC.M2.phiInf_bcMapK, "G"),
  -- reclassified G → σ (lead, 2026-12-03, ADR 0060 §6.1): the same existential NF P →+* ℚ_p as primeOfRB_spec
  (`Risch.AlgC.M2.primeOfRBS_spec, "σ"),
  (`Risch.AlgC.M2.principal_divBCK, "X"),
  (`Risch.AlgC.M2.principal_of_baseChangeK, "G"),
  (`Risch.AlgC.M2.ratBCK_C, "G"),
  (`Risch.AlgC.M2.ratBCK_X, "G"),
  (`Risch.AlgC.M2.ratBCK_algebraMap, "G"),
  (`Risch.AlgC.M2.ratBranchA2_holds, "G"),
  (`Risch.AlgC.M2.ratBranchB2_holds, "G"),
  (`Risch.AlgC.M2.ratTail2_holds, "G"),
  (`Risch.AlgC.M2.ratTail2_integral, "G"),
  (`Risch.AlgC.M2.ratTail2_notElem, "G"),
  (`Risch.AlgC.M2.ratTail_blocks, "G"),
  (`Risch.AlgC.M2.rbBranch2_integral, "G"),
  (`Risch.AlgC.M2.rbBranch2_notElem, "G"),
  (`Risch.AlgC.M2.rbPrime_facts, "G"),
  (`Risch.AlgC.M2.rb_block_ne, "G"),
  (`Risch.AlgC.M2.rb_hu_core, "G"),
  (`Risch.AlgC.M2.rb_notPrin_A, "G"),
  (`Risch.AlgC.M2.rb_notPrin_base, "G"),
  (`Risch.AlgC.M2.rb_notPrin_core, "G"),
  (`Risch.AlgC.M2.recip_mapK, "G"),
  (`Risch.AlgC.M2.redEq_baseChangeK, "σ"),
  (`Risch.AlgC.M2.relMapK_unique, "X"),
  (`Risch.AlgC.M2.remBlocks_d_ne, "G"),
  (`Risch.AlgC.M2.remTail_holds, "G"),
  (`Risch.AlgC.M2.remTail_notElem, "G"),
  (`Risch.AlgC.M2.res_entry, "G"),
  (`Risch.AlgC.M2.res_list_sum, "G"),
  (`Risch.AlgC.M2.res_sub, "G"),
  (`Risch.AlgC.M2.rk_emb, "σ"),
  (`Risch.AlgC.M2.rk_hC, "G"),
  (`Risch.AlgC.M2.rk_hcomp, "X"),
  (`Risch.AlgC.M2.rk_incl, "σ"),
  (`Risch.AlgC.M2.rk_mapP, "G"),
  (`Risch.AlgC.M2.rk_mapRingHom_comp, "G"),
  (`Risch.AlgC.M2.rk_not_inl_inr, "X"),
  (`Risch.AlgC.M2.rk_not_inr_inl, "X"),
  (`Risch.AlgC.M2.rk_place, "σ"),
  (`Risch.AlgC.M2.rk_polyMap, "X"),
  (`Risch.AlgC.M2.rk_redDivσ, "σ"),
  (`Risch.AlgC.M2.rk_trans, "X"),
  (`Risch.AlgC.M2.solveRest2_holds, "G"),
  (`Risch.AlgC.M2.sum_evZ, "G"),
  (`Risch.AlgC.M2.tdsHyps_compositum, "σ"),
  (`Risch.AlgC.M2.toPolyK_curveMap, "G"),
  (`Risch.AlgC.M2.toPoly_curveMap, "G"),
  (`Risch.AlgC.M2.toR2_resBranchA_holds, "G"),
  (`Risch.AlgC.M2.un_comp_eqK, "X"),
  (`Risch.AlgC.M2.un_exists_cK, "G"),
  (`Risch.AlgC.M2.un_memK, "X"),
  (`Risch.AlgC.M2.vxHom_comp_pCHom, "G"),
  (`Risch.AlgC.M2.vx_X_pow, "G"),
  (`Risch.AlgC.M2.vx_nT_ne, "G"),
  (`Risch.AlgC.M2.vx_pCHom, "G"),
  (`Risch.AlgC.M2.yDer_val, "G"),
  (`Risch.AlgC.M2.yNorm_mul, "G"),
  (`Risch.AlgC.M2.yNorm_ne, "G"),
  (`Risch.AlgC.M2.yVal_mulVec, "G"),
  (`Risch.AlgC.M2.yVal_yConst, "G"),
  (`Risch.AlgC.M2.yVal_yCoords, "G"),
  (`Risch.AlgC.M2.y_pow_vx, "G"),
  (`Risch.AlgC.M2.zInv_mul, "G"),
  (`Risch.AlgC.M2.zMat_det_ne, "G"),
  (`Risch.AlgC.M2.zMat_row, "G"),
  -- ADR 0058 part B B3 (Risch.AlgC.M2, RB/; for the lead's sign-off with the stage): σ (the realized or
  -- reading embedding K →+* ℚ_p of the R-B prime: ordRedK's layer, BoundNF, PrimeRB; primeOfRB_spec's σ is
  -- existential, by Realizes), E (prinOfK's expansions ε : FF C →+* K_μ⸨t⸩), G (generic in the map: τ : K →+* Ck
  -- into the algebraically closed Ck, universally quantified; φ, σ : K →+* Ck in the trace lemmas; a realization's
  -- [Algebra Ck L] only)
  (`Risch.AlgC.M1.exists_theta_eq, "G"),
  (`Risch.AlgC.M1.fibre_V_sum, "G"),
  (`Risch.AlgC.M1.res_listed_gen, "G"),
  (`Risch.AlgC.M2.card_ptsOver_ramK, "σ"),
  (`Risch.AlgC.M2.card_ptsOver_unramK, "σ"),
  (`Risch.AlgC.M2.card_rootsπK, "σ"),
  (`Risch.AlgC.M2.cl_finK, "G"),
  (`Risch.AlgC.M2.cl_infK, "G"),
  (`Risch.AlgC.M2.coeff0_eval₂K, "G"),
  (`Risch.AlgC.M2.coeff0_sum_eval₂K, "G"),
  (`Risch.AlgC.M2.coeff_zero_of_DOverK, "G"),
  (`Risch.AlgC.M2.condVecK_combUK, "E"),
  (`Risch.AlgC.M2.condVecK_zero_iff, "E"),
  (`Risch.AlgC.M2.const_of_noPoles, "G"),
  (`Risch.AlgC.M2.dom_affK, "σ"),
  (`Risch.AlgC.M2.dover_of_DOverK, "G"),
  (`Risch.AlgC.M2.dplace_of_embK, "G"),
  (`Risch.AlgC.M2.dplace_overK, "G"),
  (`Risch.AlgC.M2.dplace_over_gen, "G"),
  (`Risch.AlgC.M2.dplace_over_infK, "G"),
  (`Risch.AlgC.M2.dplace_surjK, "G"),
  (`Risch.AlgC.M2.e_eq_one_unramK, "σ"),
  (`Risch.AlgC.M2.embRK_C, "G"),
  (`Risch.AlgC.M2.embRK_bcMap, "G"),
  (`Risch.AlgC.M2.embRK_poly, "G"),
  (`Risch.AlgC.M2.embRK_sum, "G"),
  (`Risch.AlgC.M2.embRK_y, "G"),
  (`Risch.AlgC.M2.eq_embAt, "G"),
  (`Risch.AlgC.M2.eval_nred, "G"),
  (`Risch.AlgC.M2.eval₂_x_ne_zero, "G"),
  (`Risch.AlgC.M2.eval₂_y_baseChange, "G"),
  (`Risch.AlgC.M2.exists_decompK, "G"),
  (`Risch.AlgC.M2.exists_lift_ptσ, "σ"),
  (`Risch.AlgC.M2.exists_listed_of_ptK, "σ"),
  (`Risch.AlgC.M2.exists_place_of_ptK, "σ"),
  (`Risch.AlgC.M2.exists_root_liftσ, "σ"),
  (`Risch.AlgC.M2.hge_fibK, "σ"),
  (`Risch.AlgC.M2.hge_infK, "σ"),
  (`Risch.AlgC.M2.hge_offK, "σ"),
  (`Risch.AlgC.M2.hint_sepRed_of_boundNF, "σ"),
  -- B4/B5 (§11j; signed off by the lead, 2026-12-02): beside hint_sepRed_of_boundNF
  (`Risch.AlgC.M2.hint_sepRed_of_checkNF, "σ"),
  (`Risch.AlgC.M2.polyIntK_of_boundNF, "σ"),
  (`Risch.AlgC.M2.hroots_unramK, "σ"),
  (`Risch.AlgC.M2.isIntegral_eval_redσ, "σ"),
  (`Risch.AlgC.M2.isIntegral_of_mem_roots_redσ, "σ"),
  (`Risch.AlgC.M2.lift_witnessK, "σ"),
  (`Risch.AlgC.M2.mem_of_order_posK, "G"),
  (`Risch.AlgC.M2.mem_ptsOverK, "σ"),
  (`Risch.AlgC.M2.musep_redK, "σ"),
  (`Risch.AlgC.M2.natDegree_liftP_f, "σ"),
  (`Risch.AlgC.M2.natDegree_liftP_monic, "σ"),
  (`Risch.AlgC.M2.natDegree_qBarK, "σ"),
  (`Risch.AlgC.M2.neg_order_of_DOverK_inf, "G"),
  (`Risch.AlgC.M2.oEv_oRedPK, "σ"),
  (`Risch.AlgC.M2.oEv_rd_witnessK, "σ"),
  (`Risch.AlgC.M2.oRedP_liftP_monic, "σ"),
  (`Risch.AlgC.M2.ordRedK_complete, "σ"),
  (`Risch.AlgC.M2.ordRedK_complete_core, "σ"),
  (`Risch.AlgC.M2.ordRedK_sound, "σ"),
  (`Risch.AlgC.M2.ordRedK_sound_core, "σ"),
  (`Risch.AlgC.M2.orderTop_nonneg_of_DOverK, "G"),
  (`Risch.AlgC.M2.order_of_DOverK, "G"),
  (`Risch.AlgC.M2.pIntK_of_coords, "σ"),
  (`Risch.AlgC.M2.phi_aeval_sum, "G"),
  (`Risch.AlgC.M2.phi_embRK_sum, "G"),
  (`Risch.AlgC.M2.phi_poly, "G"),
  (`Risch.AlgC.M2.pi_alpha_rootσ, "σ"),
  (`Risch.AlgC.M2.primeOfRB_spec, "σ"),
  (`Risch.AlgC.M2.principal_descentK, "G"),
  (`Risch.AlgC.M2.principal_descentK_core, "G"),
  (`Risch.AlgC.M2.pt_of_overPlK, "σ"),
  (`Risch.AlgC.M2.ptsRed_inrσ, "σ"),
  (`Risch.AlgC.M2.ptsRed_witnessed_ofσ, "σ"),
  (`Risch.AlgC.M2.qBarK_monic, "σ"),
  (`Risch.AlgC.M2.qInt_finset_prodσ, "σ"),
  (`Risch.AlgC.M2.ram_ptK, "σ"),
  (`Risch.AlgC.M2.rd_aevalσ, "σ"),
  (`Risch.AlgC.M2.redDiv_alg_ofK, "σ"),
  (`Risch.AlgC.M2.redDiv_at_redK, "σ"),
  (`Risch.AlgC.M2.redDiv_frob_ofK, "σ"),
  (`Risch.AlgC.M2.redDiv_noneK, "σ"),
  (`Risch.AlgC.M2.redDiv_offK, "σ"),
  (`Risch.AlgC.M2.redF_separableK, "σ"),
  (`Risch.AlgC.M2.redP_specK, "σ"),
  (`Risch.AlgC.M2.redPoly_eq_mapσ, "σ"),
  (`Risch.AlgC.M2.redPoly_finset_prodσ, "σ"),
  (`Risch.AlgC.M2.redPoly_frobσ, "σ"),
  (`Risch.AlgC.M2.redPoly_isCoprime_of_bezoutσ, "σ"),
  (`Risch.AlgC.M2.redPoly_pi_monicK, "σ"),
  (`Risch.AlgC.M2.red_injK, "σ"),
  (`Risch.AlgC.M2.red_pt_factsσ, "σ"),
  (`Risch.AlgC.M2.resDivNF_spec, "G"),
  (`Risch.AlgC.M2.res_isAlgebraic, "G"),
  (`Risch.AlgC.M2.res_one_of_realizes, "σ"),
  (`Risch.AlgC.M2.res_resDivNFU, "G"),
  (`Risch.AlgC.M2.res_root, "G"),
  (`Risch.AlgC.M2.res_root_aux, "G"),
  (`Risch.AlgC.M2.res_zero_of_realizes, "σ"),
  (`Risch.AlgC.M2.res_zero_unlisted, "G"),
  (`Risch.AlgC.M2.rootMult_qBarK, "σ"),
  (`Risch.AlgC.M2.rootMult_qBarK_off, "σ"),
  (`Risch.AlgC.M2.roots_irrσ, "σ"),
  (`Risch.AlgC.M2.sepRed_prodK, "σ"),
  (`Risch.AlgC.M2.sep_fibreK, "σ"),
  (`Risch.AlgC.M2.sigma_eq_sum_coord, "G"),
  (`Risch.AlgC.M2.sigma_fibre_traces, "G"),
  (`Risch.AlgC.M2.single_ramK, "σ"),
  (`Risch.AlgC.M2.solvable_of_linEqK, "σ"),
  (`Risch.AlgC.M2.sum_deg_mu_eq_cardK, "σ"),
  (`Risch.AlgC.M2.sum_trK_facs, "G"),
  (`Risch.AlgC.M2.torsion_of_elementary, "G"),
  (`Risch.AlgC.M2.trK_map, "G"),
  (`Risch.AlgC.M2.trK_nred_map, "G"),
  (`Risch.AlgC.M2.trager_span, "G"),
  (`Risch.AlgC.M2.unram_ptK, "σ"),
  -- ADR 0058 part B B2 (Risch.AlgC.M2, RB/; signed off by the lead, 2026-11-30): G, each generic in the map:
  -- `Gal(Ω/ℚ)` of the splitting field `Ω ⊆ Ck` (universally quantified: `hGS`, `hGNL`, `hrat`, conjugation),
  -- ring automorphisms `σ : Ck ≃+* Ck` (S8b), embeddings `τ : NF P →+* Ck` (S10a), a ring map in `psGen_map`,
  -- `Algebra` instances (`avg_eq_trace`)
  (`Risch.AlgC.M2.adjMap_coe, "G"),
  (`Risch.AlgC.M2.aeval_map_adjMap, "G"),
  (`Risch.AlgC.M2.avgOver_map, "G"),
  (`Risch.AlgC.M2.avgOver_mem, "G"),
  (`Risch.AlgC.M2.avgP_conj, "G"),
  (`Risch.AlgC.M2.avgP_eq_stab, "G"),
  (`Risch.AlgC.M2.avgP_mem_span, "G"),
  (`Risch.AlgC.M2.avg_eq_trace, "G"),
  (`Risch.AlgC.M2.avg_eq_trace_top, "G"),
  (`Risch.AlgC.M2.exists_coeffs, "G"),
  (`Risch.AlgC.M2.fixed_mem_adjoin, "G"),
  (`Risch.AlgC.M2.formG_inv, "G"),
  (`Risch.AlgC.M2.galAtEquiv_apply, "G"),
  (`Risch.AlgC.M2.galois_mem_span, "G"),
  (`Risch.AlgC.M2.map_mem_adjoin, "G"),
  (`Risch.AlgC.M2.mem_fixingSubgroup_adjoin, "G"),
  (`Risch.AlgC.M2.mem_stab, "G"),
  (`Risch.AlgC.M2.natDegree_minpoly_map_le, "G"),
  (`Risch.AlgC.M2.natDegree_minpoly_map_le', "G"),
  (`Risch.AlgC.M2.opA_add, "G"),
  (`Risch.AlgC.M2.opA_conj, "G"),
  (`Risch.AlgC.M2.opA_smul, "G"),
  (`Risch.AlgC.M2.opA_spec, "G"),
  (`Risch.AlgC.M2.opA_sum, "G"),
  (`Risch.AlgC.M2.opA_unique, "G"),
  (`Risch.AlgC.M2.opA_zero, "G"),
  (`Risch.AlgC.M2.opQV_bij, "G"),
  (`Risch.AlgC.M2.opQ_conj, "G"),
  (`Risch.AlgC.M2.opQ_inj, "G"),
  (`Risch.AlgC.M2.opQ_mem_span, "G"),
  (`Risch.AlgC.M2.phiMap_conj, "G"),
  (`Risch.AlgC.M2.phiMap_fix, "G"),
  (`Risch.AlgC.M2.phiMap_sum, "G"),
  (`Risch.AlgC.M2.psGen_map, "G"),
  (`Risch.AlgC.M2.psiAt_conj, "G"),
  (`Risch.AlgC.M2.root_conj, "G"),
  (`Risch.AlgC.M2.stab_avgP, "G"),
  (`Risch.AlgC.M2.sum_opA_avgP, "G"),
  (`Risch.AlgC.M2.sum_univ_avgP, "G"),
  -- ADR 0058 part B B1 (Risch.AlgC.M2, RB/; signed off by the lead, 2026-11-30): G, each binds only a
  -- realization's `[Algebra Ck L]` (no ring map)
  (`Risch.AlgC.M2.CompleteOn2.sound, "G"),
  (`Risch.AlgC.M2.S_eval_ne, "G"),
  (`Risch.AlgC.M2.algReal_x_ne_const, "G"),
  (`Risch.AlgC.M2.algebraMap_rat, "G"),
  (`Risch.AlgC.M2.blockVal_logs, "G"),
  (`Risch.AlgC.M2.blockVal_root, "G"),
  (`Risch.AlgC.M2.ev0_D, "G"),
  (`Risch.AlgC.M2.ev0_apply, "G"),
  (`Risch.AlgC.M2.ev0_x, "G"),
  (`Risch.AlgC.M2.eval_ratV2, "G"),
  (`Risch.AlgC.M2.eval_zPolyAElt, "G"),
  (`Risch.AlgC.M2.eval_zPolyAElt_C, "G"),
  (`Risch.AlgC.M2.exists_algReal, "G"),
  (`Risch.AlgC.M2.g0Val_ev0, "G"),
  (`Risch.AlgC.M2.holds2_integral_explicit, "G"),
  (`Risch.AlgC.M2.holds2_sqrt2, "G"),
  (`Risch.AlgC.M2.kx_ratV2_den, "G"),
  (`Risch.AlgC.M2.kx_zcols, "G"),
  (`Risch.AlgC.M2.ratLd2_val, "G"),
  (`Risch.AlgC.M2.ratPart2_sound, "G"),
  (`Risch.AlgC.M2.toR2_holds, "G"),
  (`Risch.AlgC.M2.vx_eq_sum, "G"),
  (`Risch.AlgC.M2.vx_hom, "G"),
  (`Risch.AlgC.M2.vx_mul, "G"),
  (`Risch.AlgC.M2.vx_prod, "G"),
  -- ADR 0058 part A S3 (Risch.AlgC.M2.*; classes signed off by the lead, 2026-11-30, class X new): σ (the realized or
  -- reading embedding K →+* ℚ_p), X (FF C →+* FF D with its agreement on x, y or on ℚ(x) stated: bcMap's
  -- uniqueness, ψ extending ratBC), E (expansions), G (generic in the map: embeddings into an algebraically
  -- closed field, ρ between residue fields, coefficient maps out of ℚ, Algebra instances)
  (`Risch.AlgC.M2.b3_eval₂_mapP, "G"),
  (`Risch.AlgC.M2.b3_fin, "σ"),
  (`Risch.AlgC.M2.b3_fin_sets, "σ"), -- B5 (signed off by the lead, 2026-12-02)
  (`Risch.AlgC.M2.b3_inf, "σ"),
  (`Risch.AlgC.M2.b3_redDivσ_divBC, "σ"),
  (`Risch.AlgC.M2.b3_redPolyσ_mapP, "σ"),
  (`Risch.AlgC.M2.b3_root_factor, "G"),
  (`Risch.AlgC.M2.bcMap_unique, "X"),
  (`Risch.AlgC.M2.cb_basisFacts_transfer, "X"),
  (`Risch.AlgC.M2.cb_psi_bE, "X"),
  (`Risch.AlgC.M2.cb_psi_poly, "X"),
  (`Risch.AlgC.M2.cb_psi_yval, "X"),
  (`Risch.AlgC.M2.coeff_mapRingHom, "G"),
  (`Risch.AlgC.M2.derivative_mapRingHom, "G"),
  (`Risch.AlgC.M2.divBC_spec, "X"),
  (`Risch.AlgC.M2.ds_comp_bound, "X"),
  (`Risch.AlgC.M2.ds_exists_over, "X"),
  (`Risch.AlgC.M2.ds_ff_indep, "X"),
  (`Risch.AlgC.M2.ds_ff_span, "X"),
  (`Risch.AlgC.M2.ds_hli, "X"),
  (`Risch.AlgC.M2.ds_hsp, "X"),
  (`Risch.AlgC.M2.ds_kappa_smul, "G"),
  (`Risch.AlgC.M2.ds_psi_mk, "X"),
  (`Risch.AlgC.M2.ds_trace_const, "G"),
  (`Risch.AlgC.M2.ds_trace_coord, "G"),
  (`Risch.AlgC.M2.ds_trace_int, "X"),
  (`Risch.AlgC.M2.ds_trace_le, "X"),
  (`Risch.AlgC.M2.ebc_epsK_bcMap, "E"),
  (`Risch.AlgC.M2.ebc_epsK_ok, "E"),
  (`Risch.AlgC.M2.ebc_exists_expansion, "E"),
  (`Risch.AlgC.M2.ebc_isExpansion, "E"),
  (`Risch.AlgC.M2.ebc_liesOver, "E"),
  (`Risch.AlgC.M2.ebc_mapL_C, "G"),
  (`Risch.AlgC.M2.ebc_mapL_apply, "G"),
  (`Risch.AlgC.M2.ebc_mapL_coeff, "G"),
  (`Risch.AlgC.M2.ebc_mapL_single, "G"),
  (`Risch.AlgC.M2.ebc_orderTop_mapL, "G"),
  (`Risch.AlgC.M2.ebc_phi_ratBC, "E"),
  (`Risch.AlgC.M2.eval_mapRingHom', "G"),
  (`Risch.AlgC.M2.exists_place_over, "X"),
  (`Risch.AlgC.M2.exists_under, "X"),
  (`Risch.AlgC.M2.ffHom_ext_Q, "X"),
  (`Risch.AlgC.M2.fs_finite_valuation_ne_one, "G"),
  (`Risch.AlgC.M2.goodRed5K_of_goodRed5, "σ"),
  (`Risch.AlgC.M2.holoFn_linIndep, "G"),
  (`Risch.AlgC.M2.lb_eval₂_mapP, "G"),
  (`Risch.AlgC.M2.lb_overPl_down, "G"),
  (`Risch.AlgC.M2.lb_pt_root_injective, "G"),
  (`Risch.AlgC.M2.lb_root_factor, "G"),
  (`Risch.AlgC.M2.leftInvPK_of_leftInvP, "σ"),
  (`Risch.AlgC.M2.leftInvPK_route_a, "σ"),
  (`Risch.AlgC.M2.leftInvPK_scale, "σ"),
  (`Risch.AlgC.M2.mapRingHom_pX_pow, "G"),
  (`Risch.AlgC.M2.natDegree_mapRingHom, "G"),
  (`Risch.AlgC.M2.nm_coeff_fL_deriv, "G"),
  (`Risch.AlgC.M2.nm_coeff_pX_deriv, "G"),
  (`Risch.AlgC.M2.nm_detK_map, "G"),
  (`Risch.AlgC.M2.nm_ev_X, "G"),
  (`Risch.AlgC.M2.nm_ev_comp, "G"),
  (`Risch.AlgC.M2.nm_eval_eq, "G"),
  (`Risch.AlgC.M2.nm_eval_fL, "G"),
  (`Risch.AlgC.M2.nm_eval_map, "G"),
  (`Risch.AlgC.M2.nm_eval_pX, "G"),
  (`Risch.AlgC.M2.nm_hφ, "G"),
  (`Risch.AlgC.M2.nm_ode, "G"),
  (`Risch.AlgC.M2.nm_powSerK_fold_map, "G"),
  (`Risch.AlgC.M2.nm_powSerK_map, "G"),
  (`Risch.AlgC.M2.nm_row, "G"),
  (`Risch.AlgC.M2.nm_sMulK_map, "G"),
  (`Risch.AlgC.M2.nm_sgetK_map, "G"),
  (`Risch.AlgC.M2.nm_sgetK_map_div, "G"),
  (`Risch.AlgC.M2.nm_shiftCK_map, "G"),
  (`Risch.AlgC.M2.nm_taylorRowK_map, "G"),
  (`Risch.AlgC.M2.norm_sigma_eq_one, "σ"),
  (`Risch.AlgC.M2.norm_sigma_le_of_pIntK, "σ"),
  (`Risch.AlgC.M2.pIntK_of_norm_le, "σ"),
  (`Risch.AlgC.M2.pIntK_ratCast, "σ"),
  (`Risch.AlgC.M2.pUnitK_ratCast, "σ"),
  (`Risch.AlgC.M2.pZeroK_ratCast, "σ"),
  (`Risch.AlgC.M2.polyIntK_map, "σ"),
  (`Risch.AlgC.M2.powSerK_fold_map, "G"),
  (`Risch.AlgC.M2.powSerK_map, "G"),
  (`Risch.AlgC.M2.pow_val_inj, "G"),
  (`Risch.AlgC.M2.pt_exists_over, "G"),
  (`Risch.AlgC.M2.pt_ker_eq, "G"),
  (`Risch.AlgC.M2.pt_place_unique, "G"),
  (`Risch.AlgC.M2.ra_integral, "G"),
  (`Risch.AlgC.M2.ra_notElem, "G"),
  (`Risch.AlgC.M2.ra_notElem_prinNone, "G"),
  (`Risch.AlgC.M2.redEq_baseChange, "σ"),
  (`Risch.AlgC.M2.sMulK_map_hom, "G"),
  (`Risch.AlgC.M2.sgetK_map_hom, "G"),
  (`Risch.AlgC.M2.shiftCK_map, "G"),
  (`Risch.AlgC.M2.taylorDetR_normal, "G"),
  (`Risch.AlgC.M2.torsion_iff_red_bK, "σ"),
  (`Risch.AlgC.M2.un_comp_eq, "X"),
  (`Risch.AlgC.M2.un_mem, "X"),
  (`Risch.AlgC.M2.valuation_eq_pow_of_le_one, "G"),
  (`Risch.AlgC.M2.vp_eq_one_of_valuation_eq_one, "G"),
  (`Risch.AlgC.M2.wr_kernel_trivial, "G"),
  (`Risch.AlgC.M2.wronskianD_ne_zero, "G"),
  (`Risch.G5.K.checkK5_sound_ofR, "σ"),
  (`Risch.G5.K.exists_checkK5RestR, "σ"),
  (`Risch.G5.K.kprime5_ofR, "σ"),
  (`Risch.G5.K.overPl_iff_root_ofσ', "G"),
  (`Risch.Realiz.exists_realization, "G"),
  -- ADR 0058 part A S2 (the 42-module subset; ADR 0057 D-4's classes: A (K0-H5, H6, H8, H9, H9′),
  -- A∃ (K0-H13, H14, H15), B (evPt_inRσ), σ (kind 1) the rest)
  (`Risch.G5.K.card_rootsKσ, "σ"),
  (`Risch.G5.K.close_of_homK, "A"),
  (`Risch.G5.K.coprime_of_redAσ, "σ"),
  (`Risch.G5.K.degK_liftDiv_eq_of_principal, "σ"),
  (`Risch.G5.K.degK_liftDiv_eq_redDiv, "σ"),
  (`Risch.G5.K.degK_ptsK_eq, "σ"),
  (`Risch.G5.K.ds1_normsσ, "σ"),
  (`Risch.G5.K.embAt_compσ, "σ"),
  (`Risch.G5.K.embAt_evσ, "σ"),
  (`Risch.G5.K.embAt_rootσ, "σ"),
  (`Risch.G5.K.eq_dA_of_linEqσ, "σ"),
  (`Risch.G5.K.eq_zero_of_degK_redDiv, "σ"),
  (`Risch.G5.K.evK_subσ, "σ"),
  (`Risch.G5.K.evK_yBσ, "σ"),
  (`Risch.G5.K.evPt_inRσ, "B"),
  (`Risch.G5.K.exists_branch_approxσ, "σ"),
  (`Risch.G5.K.exists_checkK5Rest, "σ"),
  (`Risch.G5.K.exists_checked_of_resMapK, "A"),
  -- (P6, 2026-12-10: exists_checked_of_resMapK on class P, unramified, same class)
  (`Risch.AlgC.M4.P6.exists_checked_unram_P, "A"),
  -- (P6, 2026-12-10: the ramified case, same class)
  (`Risch.AlgC.M4.P6.exists_checked_ram_P, "A"),
  (`Risch.G5.K.exists_kmu_equivK, "A∃"),
  (`Risch.G5.K.exists_placeW_disc_of_ofK, "σ"),
  (`Risch.G5.K.exists_ptsRed_neσ, "σ"),
  (`Risch.G5.K.exists_ratPlaceσ, "σ"),
  (`Risch.G5.K.exists_resFieldK, "A∃"),
  -- (P6, 2026-12-10: exists_resFieldK on class P, same class)
  (`Risch.AlgC.M4.P6.exists_resField_P, "A∃"),
  (`Risch.G5.K.exists_resMap_piK, "A∃"),
  (`Risch.G5.K.exists_simple_root_Kσ, "σ"),
  (`Risch.G5.K.exists_simple_root_redσ, "σ"),
  (`Risch.G5.K.hom_eq_evKK, "A"),
  (`Risch.G5.K.intPoly_nrmKσ, "σ"),
  (`Risch.G5.K.intPoly_toKKσ, "σ"),
  (`Risch.G5.K.ker_red_of_leftInvPσ, "σ"),
  (`Risch.G5.K.liftDiv_sub, "σ"),
  (`Risch.G5.K.linEqK_redDivσ, "σ"),
  (`Risch.G5.K.map_mem_intSR_of_intσ, "σ"),
  (`Risch.G5.K.map_zLiftσ, "σ"),
  (`Risch.G5.K.mem_rootsKσ, "σ"),
  (`Risch.G5.K.natDegree_redPoly_eqσ, "σ"),
  (`Risch.G5.K.natDegree_redPoly_geσ, "σ"),
  (`Risch.G5.K.nilP_of_mapσ, "σ"),
  (`Risch.G5.K.nontorsion_redσ, "σ"),
  (`Risch.G5.K.nrmK_redPoly_zLiftσ, "σ"),
  (`Risch.G5.K.nrmK_toKK_zLiftσ, "σ"),
  (`Risch.G5.K.overPl_card_ofσ, "σ"),
  (`Risch.G5.K.overPl_iff_root_ofσ, "σ"),
  (`Risch.G5.K.overPl_of_homK, "A"),
  (`Risch.G5.K.overPl_rat_eqσ, "σ"),
  (`Risch.G5.K.pCont_specσ, "σ"),
  (`Risch.G5.K.pUnitK_of_normσ, "σ"),
  (`Risch.G5.K.polyInt_of_mapσ, "σ"),
  (`Risch.G5.K.polyZero_of_mapσ, "σ"),
  (`Risch.G5.K.primB_coeffσ, "σ"),
  (`Risch.G5.K.primB_intσ, "σ"),
  (`Risch.G5.K.primB_pIntK, "σ"),
  (`Risch.G5.K.primB_pUnitK, "σ"),
  (`Risch.G5.K.primB_unitσ, "σ"),
  (`Risch.G5.K.pt_root_injective_ofσ, "σ"),
  (`Risch.G5.K.ptsRed_applyσ, "σ"),
  (`Risch.G5.K.ptsRed_nonneg, "σ"),
  (`Risch.G5.K.ptsRed_onCurveσ, "σ"),
  (`Risch.G5.K.qInt_addσ, "σ"),
  (`Risch.G5.K.qInt_derivativeσ, "σ"),
  (`Risch.G5.K.qInt_mulσ, "σ"),
  (`Risch.G5.K.qInt_of_mapσ, "σ"),
  (`Risch.G5.K.qInt_of_pIntσ, "σ"),
  (`Risch.G5.K.qInt_toPolyσ, "σ"),
  (`Risch.G5.K.rd_algebraMap_of_coeσ, "σ"),
  (`Risch.G5.K.redDiv_applyσ, "σ"),
  (`Risch.G5.K.redDiv_deg_of, "σ"),
  (`Risch.G5.K.redDiv_nonneg, "σ"),
  (`Risch.G5.K.redDiv_nsmulσ, "σ"),
  (`Risch.G5.K.redDiv_singleσ, "σ"),
  (`Risch.G5.K.redDiv_zsmulσ, "σ"),
  (`Risch.G5.K.redP_nrmKσ, "σ"),
  (`Risch.G5.K.redPoly_addσ, "σ"),
  (`Risch.G5.K.redPoly_derivativeσ, "σ"),
  (`Risch.G5.K.redPoly_mulσ, "σ"),
  (`Risch.G5.K.redPoly_ne_zero_of_pUnitσ, "σ"),
  (`Risch.G5.K.redPoly_oneσ, "σ"),
  (`Risch.G5.K.redPoly_zLiftσ, "σ"),
  (`Risch.G5.K.redPoly_zeroσ, "σ"),
  (`Risch.G5.K.redPt_eq_of_redDiv, "σ"),
  (`Risch.G5.K.redPt_onCurveσ, "σ"),
  (`Risch.G5.K.redPt_ptBarσ, "σ"),
  (`Risch.G5.K.red_principalσ, "σ"),
  (`Risch.G5.K.ringHom_ext_OCK, "A"),
  -- (P6, 2026-12-10: ringHom_ext_OCK on class P, same class)
  (`Risch.AlgC.M4.P6.ringHom_ext_OC_P, "A"),
  (`Risch.G5.K.specialization_branchσ, "σ"),
  (`Risch.G5.K.specialization_casesσ, "σ"),
  (`Risch.G5.K.specialization_infσ, "σ"),
  (`Risch.G5.K.specialization_nonbranchσ, "σ"),
  (`Risch.G5.K.taylorRow_redσ, "σ"),
  (`Risch.G5.K.toKK_ne_zero_of_pUnitσ, "σ"),
  (`Risch.G5.K.toKK_primBσ, "σ"),
  (`Risch.G5.K.val_primB_coeffσ, "σ"),
  (`Risch.G5.K.witnessExt_holds_Fσ, "σ"),
  (`Risch.G5.K.ys_ne_nil_of_inDiscσ, "σ"),
  (`Risch.G5.K.zLift_psiσ, "σ"),
  (`Risch.G5.K.zLift_uniqueσ, "σ"),
  -- step 5 (K0-3; `atPrime_realizesK`: the service's own embedding, existential, by `Realizes`)
  (`Risch.G5.K.norm_rat_lt_one_of_pZeroσ, "σ"),
  (`Risch.G5.K.shHomσ_apply, "σ"),
  (`Risch.G5.K.pi_of_shift_dvdσ, "σ"),
  (`Risch.G5.K.rank5σ, "σ"),
  (`Risch.G5.K.res_stepσ, "σ"),
  (`Risch.G5.K.res_sheetσ, "σ"),
  (`Risch.G5.K.degK_liftDiv_nonnegσ, "σ"),
  (`Risch.G5.K.lemmaS5_ofσ, "σ"),
  (`Risch.G5.K.sheet0_factor_ofσ, "σ"),
  (`Risch.G5.K.sheetHomσ_C, "σ"),
  (`Risch.G5.K.sheetHomσ_congr, "σ"),
  (`Risch.G5.K.all_at_base_ofσ, "σ"),
  (`Risch.G5.K.powSer_specσ, "σ"),
  (`Risch.G5.K.exists_mem_LSpaceσ, "σ"),
  (`Risch.G5.K.shHom_smallσ, "σ"),
  (`Risch.G5.K.ordZ_bridgeσ, "σ"),
  (`Risch.G5.K.shHom_intσ, "σ"),
  (`Risch.G5.K.sheet0_div_ofσ, "σ"),
  (`Risch.G5.K.atPrime_realizesK, "σ"),
  (`Risch.G5.K.branch_powσ, "σ"),
  (`Risch.G5.K.sheetExp_coordsσ, "σ"),
  (`Risch.G5.K.coeff_shHomσ, "σ"),
  (`Risch.G5.K.taylorRow_specσ, "σ"),
  (`Risch.G5.K.sheet0_facts_ofσ, "σ"),
  (`Risch.G5.K.map_rangeRestrictField_symmσ, "σ"),
  (`Risch.G5.K.shHomσ_X_sub_C, "σ"),
  (`Risch.G5.K.rank_of_leftInvPσ, "σ"),
  (`Risch.G5.K.exists_Y0σ, "σ"),
  (`Risch.G5.K.coeff_shHomσ_eq_zero, "σ"),
  (`Risch.G5.K.map_comp_shiftσ, "σ"),
  (`Risch.G5.K.sheet_sub_smallσ, "σ"),
  (`Risch.G5.K.disc_place_base_ofσ, "σ"),
  (`Risch.G5.K.sum_fin_eq_eval₂K, "G"),
  (`Risch.G5.K.alpha_injOnσ, "σ"),
  (`Risch.G5.K.alpha_mem_rootsσ, "σ"),
  (`Risch.G5.K.card_rootsμσ, "σ"),
  (`Risch.G5.K.coords_finalσ, "σ"),
  (`Risch.G5.K.degK_ptsRedσ, "σ"),
  (`Risch.G5.K.degK_redDivσ, "σ"),
  (`Risch.G5.K.disc_place_facts_ofσ, "σ"),
  (`Risch.G5.K.disc_place_unique_ofσ, "σ"),
  (`Risch.G5.K.div_on_sheet0_ofσ, "σ"),
  (`Risch.G5.K.e_eq_oneK, "O"),
  (`Risch.G5.K.embσ_apply, "σ"),
  (`Risch.G5.K.embσ_eq, "σ"),
  (`Risch.G5.K.evIdeal_isPrimeσ, "σ"),
  (`Risch.G5.K.evIdeal_ne_topσ, "σ"),
  (`Risch.G5.K.evK_algHomK, "A"),
  (`Risch.G5.K.evKσ_add, "σ"),
  (`Risch.G5.K.evKσ_eq_sumσ, "σ"),
  (`Risch.G5.K.evKσ_polyB, "σ"),
  (`Risch.G5.K.evKσ_prod, "σ"),
  (`Risch.G5.K.evPtσ_algebraMap, "σ"),
  (`Risch.G5.K.evPtσ_yOC, "σ"),
  (`Risch.G5.K.ev_ys_powK, "E"),
  (`Risch.G5.K.eval₂_nredσ, "σ"),
  (`Risch.G5.K.eval₂_powModσ, "σ"),
  (`Risch.G5.K.exists_overPlσ, "σ"),
  (`Risch.G5.K.exists_over_of_liftDivσ, "σ"),
  (`Risch.G5.K.exists_place_of_point_ofσ, "σ"),
  (`Risch.G5.K.gauss_normσ, "σ"),
  (`Risch.G5.K.intPS_sheetExpσ, "σ"),
  (`Risch.G5.K.isInt_zero_res_zeroσ, "σ"),
  (`Risch.G5.K.isProdRep_toKKσ, "σ"),
  (`Risch.G5.K.ker_evPtK, "B"),
  (`Risch.G5.K.le_evIdealσ, "σ"),
  (`Risch.G5.K.liftDivK_applyσ, "σ"),
  (`Risch.G5.K.liftDiv_addσ, "σ"),
  (`Risch.G5.K.liftDiv_algK, "A"),
  (`Risch.G5.K.liftDiv_applyσ, "σ"),
  (`Risch.G5.K.liftDiv_not_overσ, "σ"),
  (`Risch.G5.K.liftDiv_onCurveσ, "σ"),
  (`Risch.G5.K.liftDiv_overσ, "σ"),
  (`Risch.G5.K.liftDiv_ratKK, "A"),
  (`Risch.G5.K.liftDiv_singleσ, "σ"),
  (`Risch.G5.K.liftDiv_zsmulσ, "σ"),
  (`Risch.G5.K.lift_eq_of_res_eqK, "A"),
  (`Risch.G5.K.lift_ev2K, "B"),
  (`Risch.G5.K.lift_res_eq_evPtK, "B"),
  (`Risch.G5.K.map_pi_eq_prodσ, "σ"),
  (`Risch.G5.K.map_rhoWK, "B"),
  (`Risch.G5.K.mem_evIdealσ, "σ"),
  (`Risch.G5.K.mem_pow_iff_specK, "O"),
  (`Risch.G5.K.mem_rootsμσ, "σ"),
  (`Risch.G5.K.natDegree_mu_leσ, "σ"),
  (`Risch.G5.K.norm_coeff_C_mul_pow_leσ, "σ"),
  (`Risch.G5.K.norm_coeff_map_leσ, "σ"),
  (`Risch.G5.K.norm_embσ, "σ"),
  (`Risch.G5.K.norm_eq_one_of_pUnitσ, "σ"),
  (`Risch.G5.K.norm_eval₂_le_oneσ, "σ"),
  (`Risch.G5.K.norm_eval₂_lt_oneσ, "σ"),
  (`Risch.G5.K.norm_le_one_of_pIntσ, "σ"),
  (`Risch.G5.K.norm_le_one_of_rootσ, "σ"),
  (`Risch.G5.K.norm_lt_one_of_nilPσ, "σ"),
  (`Risch.G5.K.norm_lt_one_of_pZero'σ, "σ"),
  (`Risch.G5.K.norm_lt_one_of_pZeroσ, "σ"),
  (`Risch.G5.K.norm_rat_le_one_of_pIntσ, "σ"),
  (`Risch.G5.K.norm_xA_le_oneσ, "σ"),
  (`Risch.G5.K.not_overPlσ_off, "σ"),
  (`Risch.G5.K.one_le_degK_ptsKσ, "σ"),
  (`Risch.G5.K.ordK_bridge_finσ, "σ"),
  (`Risch.G5.K.ordK_bridge_finσ_gen, "σ"),
  (`Risch.G5.K.ordK_bridge_infσ, "σ"),
  (`Risch.G5.K.ordK_bridgeσ, "σ"),
  (`Risch.G5.K.ordK_transcσ, "σ"),
  (`Risch.G5.K.order_on_branchσ, "σ"),
  (`Risch.G5.K.overPl_atMostOneσ, "σ"),
  (`Risch.G5.K.overPl_conj_iffK, "A"),
  (`Risch.G5.K.overPl_finiteσ, "σ"),
  (`Risch.G5.K.overPl_inl_eqσ, "σ"),
  (`Risch.G5.K.overPl_inl_iffσ, "σ"),
  (`Risch.G5.K.overPl_of_eqσ, "σ"),
  (`Risch.G5.K.overPl_onCurveσ, "σ"),
  (`Risch.G5.K.overPl_uniqueσ, "σ"),
  (`Risch.G5.K.overPlσ_card_inf, "σ"),
  (`Risch.G5.K.pInt_of_normσ, "σ"),
  (`Risch.G5.K.pZero_of_normσ, "σ"),
  (`Risch.G5.K.poly_smallσ, "σ"),
  (`Risch.G5.K.ptsK_apply_finσ, "σ"),
  (`Risch.G5.K.ptsKσ_apply, "σ"),
  (`Risch.G5.K.ratPt_eqK, "E"),
  (`Risch.G5.K.redDivσ_add, "σ"),
  (`Risch.G5.K.redPolyσ_X, "σ"),
  (`Risch.G5.K.redPolyσ_map_int, "σ"),
  (`Risch.G5.K.resW_algebraMapK, "E"),
  (`Risch.G5.K.resW_yOCK, "E"),
  (`Risch.G5.K.sheet0_vanish_ofσ, "σ"),
  (`Risch.G5.K.sheet_vanish_ofσ, "σ"),
  (`Risch.G5.K.shift_coprimeσ, "σ"),
  (`Risch.G5.K.shift_smallσ, "σ"),
  (`Risch.G5.K.spec_eq_zero_of_not_memK, "O"),
  (`Risch.G5.K.spec_ge_of_memK, "O"),
  (`Risch.G5.K.spec_nonnegK, "O"),
  (`Risch.G5.K.sθσ_comp, "σ"),
  (`Risch.G5.K.sθσ_ev, "σ"),
  (`Risch.G5.K.toKKσ_polyB, "σ"),
  (`Risch.G5.K.val_const_eq_oneσ, "σ"),
  (`Risch.G5.K.ys_pow_liftK, "B"),
  (`Risch.GC.K.DegOnePrime.Realizes.isInt_iff, "σ"),
  (`Risch.GC.K.DegOnePrime.Realizes.res_eq, "σ"),
  (`Risch.GC.K.DegOnePrimeSystem.realizes, "σ")]

/-- The named exceptions to the predicate's "G5 name ending in 5" rule (lead, 2026-11-25): each
reused declaration may mention exactly the listed `…5` constant, and nothing else the predicate flags.
Reason: `Risch.G5.disc5` is ADR 0023's disc over `ℚ_p`, `ℤ_p` (no `ℚ`); its name ends in 5 like G5's
ℚ-only executable layer, which the rule is for. -/
def ends5Exempt : List (Name × Name) := [
  (`Risch.G5.disc5_hyp, `Risch.G5.disc5),
  (`Risch.G5.res5, `Risch.G5.disc5)]

/-- The ℚ declarations reused unchanged (build notes, steps 1–5). -/
def reused : List (Name × String) := [
  (`Risch.G5.disc5_hyp, "step 5, DiscData (ends5Exempt: disc5)"),
  (`Risch.G5.res5, "step 5, Kprime5 (ends5Exempt: disc5)"),
  (`Risch.G5.dist_X_pow, "step 5, DiscKernel"),
  (`Risch.G5.disc_kernel5, "step 5, DiscKernel"),
  (`Risch.G5.unit_split, "step 5, DiscData"),
  (`Risch.G5.disc5, "step 5, DiscData"),
  (`Risch.G5.sum_ordZ_zero, "step 5, RiemReduced"),
  (`Risch.G5.degK_zsmul, "step 5, RiemReduced"),
  (`Risch.G5.dvd_char_iff, "step 5, ResStep"),
  (`Risch.G5.coeff_rec, "step 5, PowSer"),
  (`Risch.G5.mem_holoIdx, "step 5, S1Prep"),
  (`Risch.G5.dist_of_isDist, "step 5, S1Prep"),
  (`Risch.G5.ps_eq_map, "step 5, S1Prep"),
  (`Risch.G5.norm_le_inv_of_lt_one, "step 5, RankLeftInv"),
  (`Risch.G5.norm_sum_lt_one, "step 5, RankLeftInv"),
  (`Risch.G5.norm_natCast_le_one', "step 5, S0Small"),
  (`Risch.G5.mul_le_one_of, "step 5, S0Small"),
  (`Risch.G5.small_mul_int, "step 5, S0Small"),
  (`Risch.G5.intPS_inv_of_unit, "step 5, Kprime5"),
  (`Risch.G5.cstK, "step 1, RiemDefs"),
  (`Risch.G5.LKq, "step 1, RiemDefs"),
  (`Risch.G5.RatK, "step 1, RiemDefs"),
  (`Risch.G5.length_holo_j, "step 1, HoloCount"),
  (`Risch.G5.length_holoIdx, "step 1, HoloCount"),
  (`Risch.G5.exists_branch_n, "step 1, Sheets"),
  (`Risch.G5.exists_primitiveRoot_zmod, "step 1, Sheets"),
  (`Risch.G5.exists_primitiveRoot_padic, "step 1, Sheets"),
  (`Risch.G5.evQ, "step 1, EvQ"),
  (`Risch.G5.evQ_coe, "step 1, EvQ"),
  (`Risch.G5.exists_div_dist, "step 1, EvQ"),
  (`Risch.G5.X_sub_C_pow_dvd_iff, "step 1, EvQ"),
  (`Risch.G5.sum_zip_fin, "step 1, NormWdiv"),
  (`Risch.G5.mulMatG, "step 2, RedNorm"),
  (`Risch.G5.mulMatK_eq, "step 2, RedNorm"),
  (`Risch.G5.map_mulMatG, "step 2, RedNorm"),
  (`Risch.G5.extN, "step 2, RedNorm"),
  (`Risch.G5.extN_fin, "step 2, RedNorm"),
  (`Risch.G5.row_mulMatG, "step 2, RedNorm"),
  (`Risch.G5.det_mulMatG_eq_prod, "step 2, RedNorm"),
  (`Risch.G5.pow_eq_pow_unique', "step 2, RedNorm"),
  (`Risch.G5.exists_brK, "step 2, RedNorm"),
  (`Risch.G5.brK_spec', "step 2, RedNorm"),
  (`Risch.G5.brK_eq, "step 2, RedNorm"),
  (`Risch.G5.shiftRH, "step 2, RedNorm"),
  (`Risch.G5.shiftRH_apply, "step 2, RedNorm"),
  (`Risch.G5.shiftK_nrmK, "step 2, RedNorm"),
  (`Risch.G5.ofENat_add, "step 2, RedNorm"),
  (`Risch.G5.ofENat_sum, "step 2, RedNorm"),
  (`Risch.G5.order_prod, "step 2, RedNorm"),
  (`Risch.G5.ordK_fibre, "step 2, RedNorm"),
  (`Risch.G5.sumCX, "step 2, RedNormNe"),
  (`Risch.G5.sumCX_coeff, "step 2, RedNormNe"),
  (`Risch.G5.sumCX_natDegree, "step 2, RedNormNe"),
  (`Risch.G5.sumCX_ne_zero, "step 2, RedNormNe"),
  (`Risch.G5.prime_X_pow_sub_C, "step 2, RedNormNe"),
  (`Risch.G5.nrmK_ne_zero_of_prime, "step 2, RedNormNe"),
  (`Risch.G5.nrmK_ne_zero, "step 2, RedNormNe"),
  (`Risch.G5.order_map_field, "step 2, RiemMap"),
  (`Risch.G5.constantCoeff_map_field, "step 2, RiemMap"),
  (`Risch.G5.shiftK_map, "step 2, RiemMap"),
  (`Risch.G5.nrmK_map, "step 2, RiemMap"),
  (`Risch.G5.onCurve_of_branch, "step 2, RiemMap"),
  (`Risch.G5.brK_off, "step 2, RiemMap"),
  (`Risch.G5.eval_map_field, "step 2, RiemMap"),
  (`Risch.G5.brK_map, "step 2, RiemMap"),
  (`Risch.G5.ordK_map, "step 2, RiemMap"),
  (`Risch.G5.mem_adj_left, "step 2, RiemClass"),
  (`Risch.G5.mem_adj_right, "step 2, RiemClass"),
  (`Risch.G5.ConjK, "step 2, RiemClass"),
  (`Risch.G5.conjK_refl, "step 2, RiemClass"),
  (`Risch.G5.fieldRange_conj, "step 2, RiemClass"),
  (`Risch.G5.conjK_symm, "step 2, RiemClass"),
  (`Risch.G5.conjK_trans, "step 2, RiemClass"),
  (`Risch.G5.ConjPt, "step 2, RiemClass"),
  (`Risch.G5.conjSetoid, "step 2, RiemClass"),
  (`Risch.G5.ratK_conj, "step 2, RiemClass"),
  (`Risch.G5.algHom_eval_map, "step 2, RiemClass"),
  (`Risch.G5.ordK_conj, "step 2, RiemClass"),
  (`Risch.G5.onCurve_conj, "step 2, RiemClass"),
  (`Risch.G5.card_conj_ge, "step 2, RiemClass"),
  (`Risch.G5.exists_conj_pow, "step 2, RiemClass"),
  (`Risch.G5.ratK_transc, "step 2, RiemClass"),
  (`Risch.G5.order_coe_poly, "step 2, RedFibre"),
  (`Risch.G5.order_shiftK, "step 2, RedFibre"),
  (`Risch.G5.ofENat_natCast, "step 2, RedFibre"),
  (`Risch.G5.ofENat_nonneg, "step 2, RedFibre"),
  (`Risch.G5.ordK_branch_eq, "step 2, RedFibre"),
  (`Risch.G5.ordK_nonneg_aff, "step 2, RedFibre"),
  (`Risch.G5.ptsOver, "step 2, RedFibre"),
  (`Risch.G5.mem_ptsOver, "step 2, RedFibre"),
  (`Risch.G5.sum_fibre, "step 2, RedFibre"),
  (`Risch.G5.IntPS.mul, "step 2, PSInt"),
  (`Risch.G5.IntPS.add, "step 2, PSInt"),
  (`Risch.G5.intPS_one, "step 2, PSInt"),
  (`Risch.G5.IntPS.pow, "step 2, PSInt"),
  (`Risch.G5.intPS_sum, "step 2, PSInt"),
  (`Risch.G5.toZp, "step 2, PSInt"),
  (`Risch.G5.liftZ, "step 2, PSInt"),
  (`Risch.G5.map_liftZ, "step 2, PSInt"),
  (`Risch.G5.intPS_map, "step 2, PSInt"),
  (`Risch.G5.map_ι_injective, "step 2, PSInt"),
  (`Risch.G5.liftZP, "step 2, PSInt"),
  (`Risch.G5.coeff_liftZP', "step 2, PSInt"),
  (`Risch.G5.map_liftZP, "step 2, PSInt"),
  (`Risch.G5.coeff_liftZP, "step 2, PSInt"),
  (`Risch.G5.intPS_branch, "step 2, PSInt"),
  (`Risch.G5.norm_sub_le_max', "step 2, DistProd"),
  (`Risch.G5.DiscPoly, "step 2, DistProd"),
  (`Risch.G5.discPoly_one, "step 2, DistProd"),
  (`Risch.G5.DiscPoly.mul_X_sub_C, "step 2, DistProd"),
  (`Risch.G5.prod_X_sub_C_disc, "step 2, DistProd"),
  (`Risch.G5.norm_algebraMap_Qp, "step 2, DistProd"),
  (`Risch.G5.int_of_disc, "step 2, DistProd"),
  (`Risch.G5.isDistinguishedAt_liftZP, "step 2, DistProd"),
  (`Risch.G5.isDistinguishedAt_pow, "step 2, DistProd"),
  (`Risch.G5.shiftK_ne_zero, "step 2, RedDisc"),
  (`Risch.G5.eq_of_pow_eq_of_isUnit, "step 2, RootSep"),
  (`Risch.G5.eq_of_pow_eq_of_norm_sub_lt, "step 2, RootSep"),
  (`Risch.G5.resT, "step 2, RootSep"),
  (`Risch.G5.resT_mk, "step 2, RootSep"),
  (`Risch.G5.isUnit_of_resT_ne_zero, "step 2, RootSep"),
  (`Risch.G5.eq_of_pow_eq_trunc, "step 2, RootSep"),
  (`Risch.G5.evQ_comp, "step 2, RootSep"),
  (`Risch.G5.exists_simple_root, "step 2, RedGood"),
  (`Risch.G5.rescale_coe, "step 2, DivSheet"),
  (`Risch.G5.aeval_mk_coe, "step 2, DivSheet"),
  (`Risch.G5.intPS_coe, "step 2, SheetInt"),
  (`Risch.G5.IntP, "step 2, SheetInt"),
  (`Risch.G5.IntP.add, "step 2, SheetInt"),
  (`Risch.G5.IntP.mul, "step 2, SheetInt"),
  (`Risch.G5.intP_C, "step 2, SheetInt"),
  (`Risch.G5.intP_one, "step 2, SheetInt"),
  (`Risch.G5.IntP.pow, "step 2, SheetInt"),
  (`Risch.G5.intP_X_add_C, "step 2, SheetInt"),
  (`Risch.G5.intP_sum, "step 2, SheetInt"),
  (`Risch.G5.intP_shift, "step 2, SheetInt"),
  (`Risch.G5.ordK_eq_zero_of_not_root, "step 3"),
  (`Risch.G5.IsProdRep, "step 3"),
  (`Risch.G5.sheetK, "step 3"),
  (`Risch.G5.eval₂_sumCX, "step 3"),
  (`Risch.G5.sheet_hom, "step 3"),
  (`Risch.G5.nrmK_mul, "step 3"),
  (`Risch.G5.ordK_mul, "step 3"),
  (`Risch.G5.ordK_pos_iff, "step 3"),
  (`Risch.G5.ordInt, "step 3"),
  (`Risch.G5.ordInt_mul, "step 3"),
  (`Risch.G5.ordInt_eq_zero_iff, "step 3"),
  (`Risch.G5.ordInt_nonneg, "step 3"),
  (`Risch.G5.ordInt_ge_iff, "step 3"),
  (`Risch.G5.ordInt_uniformizer, "step 3"),
  (`Risch.G5.eq_mul_ordV, "step 3"),
  (`Risch.G5.polyDvd_of_dist, "step 3"),
  (`Risch.G5.dvd_mul_of_dvd_dist, "step 3"),
  (`Risch.G5.dist_prod, "step 3"),
  (`Risch.G5.dvd_prod_of_dvd_dist, "step 3"),
  (`Risch.G5.geom_prim, "step 3"),
  (`Risch.G5.sheets_sep, "step 3"),
  (`Risch.G5.coeff_mul_mem, "step 3"),
  (`Risch.G5.sumCX_map, "step 3"),
  (`Risch.G5.IsCoprime.comp', "step 3"),
  (`Risch.G5.polyB, "step 3"),
  (`Risch.G5.nrmK_polyB, "step 3"),
  (`Risch.G5.ordK_polyB, "step 3"),
  (`Risch.G5.ordK_ne_top_aff, "step 3"),
  (`Risch.G5.card_class_le, "step 4"),
  (`Risch.G5.card_idxW, "step 4"),
  (`Risch.G5.card_idxW_ge, "step 4"),
  (`Risch.G5.card_idxW_j, "step 4"),
  (`Risch.G5.class_le_arith, "step 4"),
  (`Risch.G5.coeff_comp_X_add_C_top, "step 4"),
  (`Risch.G5.comp_mem_map_C, "step 4"),
  (`Risch.G5.cstK_eq_polyB, "step 4"),
  (`Risch.G5.cstK_map, "step 4"),
  (`Risch.G5.degK_add, "step 4"),
  (`Risch.G5.exists_clear_poles, "step 4"),
  (`Risch.G5.exists_cond, "step 4"),
  (`Risch.G5.exists_indep_ker, "step 4"),
  (`Risch.G5.fibOver, "step 4"),
  (`Risch.G5.idxW, "step 4"),
  (`Risch.G5.invRH, "step 4"),
  (`Risch.G5.invRH_eq_sum, "step 4"),
  (`Risch.G5.invRH_reverse, "step 4"),
  (`Risch.G5.le_exp_neg_one, "step 4"),
  (`Risch.G5.le_mul_ceil, "step 4"),
  (`Risch.G5.list_sum_map_range, "step 4"),
  (`Risch.G5.mem_fibOver, "step 4"),
  (`Risch.G5.mem_max_iff, "step 4"),
  (`Risch.G5.natDegree_nrmK_eq, "step 4"),
  (`Risch.G5.norm_ι, "step 4"),
  (`Risch.G5.nrmK_dvd, "step 4"),
  (`Risch.G5.nrmK_ne_zero_of_ne, "step 4"),
  (`Risch.G5.nrmK_zero, "step 4"),
  (`Risch.G5.ofENat_ge, "step 4"),
  (`Risch.G5.ofENat_top, "step 4"),
  (`Risch.G5.oqZ, "step 4"),
  (`Risch.G5.ordK_adjoin, "step 4"),
  (`Risch.G5.ordK_aff_nonneg, "step 4"),
  (`Risch.G5.ordK_branch_ge, "step 4"),
  (`Risch.G5.ordK_cstK_aff, "step 4"),
  (`Risch.G5.ordK_cstK_inf, "step 4"),
  (`Risch.G5.ordK_eq_ordZ, "step 4"),
  (`Risch.G5.ordK_inf_ge_of_weight, "step 4"),
  (`Risch.G5.ordK_ne_top, "step 4"),
  (`Risch.G5.ordK_nonbranch_ge, "step 4"),
  (`Risch.G5.ordZ, "step 4"),
  (`Risch.G5.orderTop_invRH, "step 4"),
  (`Risch.G5.orderTop_pow', "step 4"),
  (`Risch.G5.orderTop_sum_unique, "step 4"),
  (`Risch.G5.ptx, "step 4"),
  (`Risch.G5.riemann_core, "step 4"),
  (`Risch.G5.sum_ceil, "step 4"),
  (`Risch.G5.sum_gaps, "step 4"),
  (`Risch.G5.sum_oqZ_fibre, "step 4"),
  (`Risch.G5.sum_ordK_fibOver, "step 4"),
  (`Risch.G5.sum_range_add_div, "step 4"),
  (`Risch.G5.tayK, "step 4")]

elab "#k03_binder_scan" : command => do
  let env ← getEnv
  let inScope (n : Name) : Bool := match env.getModuleIdxFor? n with
    | some i => (`Risch.G5.K).isPrefixOf env.header.moduleNames[i.toNat]! ||
      (`Risch.AlgC.M2).isPrefixOf env.header.moduleNames[i.toNat]! ||
      (`Risch.AlgC.M3).isPrefixOf env.header.moduleNames[i.toNat]! ||
      (`Risch.AlgC.M4).isPrefixOf env.header.moduleNames[i.toNat]! ||
      -- the generic move (lead, 2026-12-24): the ℚ-free declarations of these folders, moved verbatim with their
      -- names, live under `Risch/Algebraic/Generic/`; they stay in the scan's scope
      (`Risch.Algebraic.Generic.G5.K).isPrefixOf env.header.moduleNames[i.toNat]! ||
      (`Risch.Algebraic.Generic.AlgC.M2).isPrefixOf env.header.moduleNames[i.toNat]! ||
      (`Risch.Algebraic.Generic.AlgC.M3).isPrefixOf env.header.moduleNames[i.toNat]! ||
      (`Risch.Algebraic.Generic.AlgC.M4).isPrefixOf env.header.moduleNames[i.toNat]!
    | none => scanThisFile
  let exp : NameSet := expectedBinders.foldl (fun s (n, _) => s.insert n) {}
  let mut found : NameSet := {}
  let mut unlisted : Array Name := #[]
  let mut nrows : Nat := 0
  for (n, ci) in env.constants.toList do
    let .thmInfo _ := ci | continue
    if !inScope n then continue
    if !hasMapBinder ci.type then continue
    nrows := nrows + 1
    match autoRoot n with
    | some r =>
      let ok := match env.find? r with
        | some (.thmInfo _) => exp.contains r
        | some _ => true
        | none => false
      if !ok then unlisted := unlisted.push n
      -- amendment (lead, 2026-12-03; ADR 0060 S3): a listed theorem carries its class to its
      -- auto-generated lemmas, and counts as found when only they bind the map (e.g. `omega`'s
      -- `_proof_` lemmas over a realization in `resZero3_iff`'s proof)
      if ok && exp.contains r then found := found.insert r
    | none =>
      if exp.contains n then found := found.insert n else unlisted := unlisted.push n
  let missing := expectedBinders.filter (fun (n, _) => !found.contains n) |>.map (·.1)
  unless unlisted.isEmpty && missing.isEmpty do
    throwError "binder scan (T8): not in D-4's list: {unlisted.toList}; listed but not found: {missing}"
  logInfo m!"binder scan: {nrows} theorems with a map binder, {expectedBinders.length} listed, all classified"

elab "#k03_reuse_scan" : command => do
  let env ← getEnv
  let mut bad : Array String := #[]
  for (n, _) in reused do
    match env.find? n with
    | none => bad := bad.push s!"{n}: not found"
    | some ci =>
      let cs := ci.type.getUsedConstants.filter fun d =>
        d == ``Rat || ((`Risch.GC).isPrefixOf d && !(`Risch.GC.K).isPrefixOf d) ||
          ((`Risch.G5).isPrefixOf d && d.toString.endsWith "5" && !ends5Exempt.contains (n, d))
      if !cs.isEmpty then bad := bad.push s!"{n}: {cs.toList}"
  unless bad.isEmpty do
    throwError "reuse scan: reused declarations reading ℚ: {bad.toList}"
  logInfo m!"reuse scan: {reused.length} reused declarations, none reads ℚ in its type"

end Adr57K03Binders

open Adr57K03Binders in
#k03_binder_scan
open Adr57K03Binders in
#k03_reuse_scan
