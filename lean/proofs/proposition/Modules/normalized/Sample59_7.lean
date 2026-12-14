import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1163962800 (.node 529074000 (.node 133024320 (.node 99768240 (.leaf 77597520) .empty) (.leaf 155195040)) (.node 734191920 (.leaf 594914320) (.leaf 872972100))) (.node 1696060080 (.node 1396755360 (.node 1355674320 (.leaf 1189828640) .empty) (.leaf 1522105200)) (.node 1762572240 (.leaf 1745944200) (.leaf 1784742960))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 59 7 32590958400) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3237932880 (.node 2687695920 (.node 2405523120 (.node 2302059760 (.leaf 2095133040) .empty) (.leaf 2618916300)) (.node 2916753840 (.leaf 2819376560) (.leaf 3026303280))) (.node 3414290880 (.node 3358864080 (.leaf 3336693360) (.leaf 3392120160)) (.node 3811978170 (.leaf 3788169840) (.leaf 3993287760))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 59 7 32590958400) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1923601680 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 59 7 32590958400) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5088180240 (.node 4955155920 (.node 4655851200 (.node 4614770160 (.leaf 4423058640) .empty) (.leaf 4781201040)) (.node 5021668080 (.leaf 5005040040) (.leaf 5043838800))) (.node 5664618960 (.node 5354228880 (.leaf 5182697520) (.leaf 5561155600)) (.node 5946791760 (.leaf 5878012140) (.leaf 6052606560))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 59 7 32590958400) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6750984240 (.node 6617959920 (.node 6497028720 (.node 6285399120 (.leaf 6175849680) .empty) (.leaf 6595789200)) (.node 6673386720 (.leaf 6651216000) (.leaf 6684472080))) (.node 7682154480 (.node 7071074010 (.leaf 7047265680) (.leaf 7252383600)) (.node 8040296880 (.leaf 7914947040) (.leaf 8214251760))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 59 7 32590958400) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6078472400 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 59 7 32590958400) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4132067940 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 59 7 32590958400) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 9152423280 (.node 8820251440 (.node 8347276080 (.node 8302934640 (.leaf 8280763920) .empty) (.leaf 8613324720)) (.node 8923714800 (.leaf 8828210160) (.leaf 9137107980))) (.node 9544494960 (.node 9337568240 (.node 9311702400 (.leaf 9205887600) .empty) (.leaf 9434945520)) (.node 9854885040 (.leaf 9756124560) (.leaf 9910311840))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 59 7 32590958400) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 11299392720 (.node 10527396880 (.node 10330169850 (.node 10010080080 (.leaf 9943567920) .empty) (.leaf 10511479440)) (.node 10996025040 (.leaf 10941250320) (.leaf 11174042880))) (.node 11600829240 (.node 11539859760 (.leaf 11523231720) (.leaf 11562030480)) (.node 11872420560 (.leaf 11606371920) (.leaf 12087306000))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 59 7 32590958400) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 9932482560 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 59 7 32590958400) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 13113980880 (.node 12596664080 (.node 12464983440 (.node 12411519120 (.leaf 12396203820) .empty) (.leaf 12570798240)) (.node 12803590800 (.leaf 12694041360) (.leaf 13015220400))) (.node 13269175920 (.node 13191578400 (.leaf 13169407680) (.leaf 13202663760)) (.node 13786492720 (.leaf 13589265690) (.leaf 14200346160))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 59 7 32590958400) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 15346401840 (.node 14859925080 (.node 14798955600 (.node 14782327560 (.leaf 14558488560) .empty) (.leaf 14821126320)) (.node 15131516400 (.leaf 14865467760) (.leaf 15173842320))) (.node 15829894080 (.node 15655299660 (.leaf 15480705240) (.leaf 15724079280)) (.node 16062686640 (.leaf 15855759920) (.leaf 16274316240))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 59 7 32590958400) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 14255120880 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 59 7 32590958400) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 12182810640 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 59 7 32590958400) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 8264135880 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 59 7 32590958400) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 17514216720 (.node 16528271760 (.node 16461759600 (.node 16450674240 (.leaf 16428503520) .empty) (.leaf 16495015680)) (.node 17045588560 (.leaf 16848361530) (.leaf 17459442000))) (.node 18080222160 (.node 18041423400 (.node 17817584400 (.leaf 17562905360) .empty) (.leaf 18058051440)) (.node 18124563600 (.leaf 18119020920) (.leaf 18390612240))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 59 7 32590958400) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 19640340720 (.node 19088989920 (.node 18983175120 (.node 18914395500 (.leaf 18605497680) .empty) (.leaf 19075296240)) (.node 19393410960 (.leaf 19321782480) (.leaf 19533412080))) (.node 19787367600 (.node 19720855440 (.leaf 19709770080) (.leaf 19754111520)) (.node 20718537840 (.leaf 20304684400) (.leaf 20773312560))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 59 7 32590958400) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 18432938160 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 59 7 32590958400) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 21692034000 (.node 21339318000 (.node 21300519240 (.node 21076680240 (.leaf 20980429470) .empty) (.leaf 21317147280)) (.node 21383659440 (.leaf 21378116760) (.leaf 21649708080))) (.node 22334392080 (.node 22173491340 (.leaf 21864593520) (.leaf 22242270960)) (.node 22652506800 (.leaf 22348085760) (.leaf 22968865920))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 59 7 32590958400) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 24559615080 (.node 23610066480 (.node 23356853520 (.node 23046463440 (.leaf 23013207360) .empty) (.leaf 23563780240)) (.node 24081097040 (.leaf 23977633680) (.leaf 24239525310))) (.node 24642755280 (.node 24598413840 (.leaf 24576243120) (.leaf 24637212600)) (.node 24908803920 (.leaf 24709267440) (.leaf 24951129840))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 59 7 32590958400) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 22979951280 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 59 7 32590958400) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 20822001200 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 59 7 32590958400) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 26227961760 (.node 25593487920 (.node 25432587180 (.node 25374389040 (.leaf 25193328160) .empty) (.leaf 25501366800)) (.node 25788242480 (.leaf 25607181600) (.leaf 25911602640))) (.node 26615949360 (.node 26272303200 (.leaf 26239047120) (.leaf 26305559280)) (.node 26869162320 (.leaf 26822876080) (.leaf 27154567440))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 59 7 32590958400) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 28210225680 (.node 27857509680 (.node 27818710920 (.node 27659988720 (.leaf 27498621150) .empty) (.leaf 27835338960)) (.node 27901851120 (.leaf 27896308440) (.leaf 27968363280))) (.node 28691683020 (.node 28452424000 (.leaf 28382785200) (.leaf 28633484880)) (.node 28852583760 (.leaf 28760462640) (.leaf 28866277440))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 59 7 32590958400) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 27236729520 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 59 7 32590958400) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 30413663280 (.node 29564655120 (.node 29487057600 (.node 29215466280 (.leaf 29170698480) .empty) (.leaf 29531399040)) (.node 29958611760 (.leaf 29875045200) (.leaf 30081971920))) (.node 30919084560 (.node 30757716990 (.leaf 30495825360) (.leaf 30838888080)) (.node 31155404280 (.leaf 31116605520) (.leaf 31160946960))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 59 7 32590958400) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 32306434160 (.node 31892580720 (.node 31641881040 (.node 31469321520 (.leaf 31271800560) .empty) (.leaf 31711519840)) (.node 32019558480 (.leaf 31950778860) (.leaf 32125373280))) (.node 32790494880 (.node 32513360880 (.leaf 32429794320) (.leaf 32746153440)) (.node 33134141040 (.leaf 32823750960) (.leaf 33217707600))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 59 7 32590958400) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 31227459120 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 59 7 32590958400) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 29047338320 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 59 7 32590958400) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 25123689360 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 59 7 32590958400) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 16381244880 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 59 7 32590958400) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 34414500120 (.node 34016812830 (.node 33696723060 (.node 33672759120 (.leaf 33522128640) .empty) (.leaf 33754921200)) (.node 34178180400 (.leaf 34097983920) (.leaf 34375701360))) (.node 34728417360 (.node 34492097640 (.node 34486554960 (.leaf 34420042800) .empty) (.leaf 34530896400)) (.node 35209874700 (.leaf 35151676560) (.leaf 35233838640))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 59 7 32590958400) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 72398486160 (.node 36049590720 (.node 35772456720 (.node 35688890160 (.leaf 35565530000) .empty) (.leaf 36005249280)) (.node 72186856560 (.leaf 36082846800) (.leaf 72219414960))) (.node 73019266320 (.node 72605412880 (.leaf 72485783370) (.leaf 72805873140)) (.node 73640046480 (.leaf 73329656400) (.leaf 73662217200))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 59 7 32590958400) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 35384469120 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 59 7 32590958400) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 74551817340 (.node 74069115120 (.node 73902684240 (.node 73795241520 (.leaf 73728729360) .empty) (.leaf 74028034080)) (.node 74234960800 (.leaf 74211817680) (.leaf 74260826640))) (.node 74895715440 (.node 74726411760 (.leaf 74690597520) (.leaf 74829875120)) (.node 75291765120 (.leaf 75269594400) (.leaf 75325021200))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 59 7 32590958400) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 76278362160 (.node 75630194640 (.node 75445952400 (.node 75424789440 (.leaf 75358277280) .empty) (.leaf 75478510800)) (.node 75744879210 (.leaf 75657582000) (.leaf 75864508720))) (.node 76937941080 (.node 76899142320 (.leaf 76588752240) (.leaf 76921313040)) (.node 77054337360 (.leaf 76987825200) (.leaf 77287129920))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 59 7 32590958400) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 75347191920 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 59 7 32590958400) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 73678845240 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 59 7 32590958400) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 78295897680 (.node 77949693360 (.node 77604574320 (.node 77494056640 (.leaf 77470913520) .empty) (.leaf 77810913180)) (.node 78088970960 (.leaf 77985507600) (.leaf 78154811280))) (.node 78683885280 (.node 78606287760 (.node 78584117040 (.leaf 78528690240) .empty) (.leaf 78617373120)) (.node 78737606640 (.leaf 78705048240) (.leaf 78889290480))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 59 7 32590958400) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 80313433200 (.node 80180408880 (.node 79847848080 (.node 79123604560 (.leaf 79003975050) .empty) (.leaf 80158238160)) (.node 80246921040 (.leaf 80197036920) (.leaf 80274634440))) (.node 81208789200 (.node 80863670160 (.leaf 80546225760) (.leaf 81070009020)) (.node 81348066800 (.leaf 81244603440) (.leaf 81413907120))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 59 7 32590958400) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 78916677840 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 59 7 32590958400) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 82148386320 (.node 81876468960 (.node 81843212880 (.node 81787786080 (.leaf 81554993520) .empty) (.leaf 81865383600)) (.node 81964144080 (.leaf 81942981120) (.leaf 81996702480))) (.node 82784615760 (.node 82263070890 (.leaf 82175773680) (.leaf 82382700400)) (.node 83439504720 (.leaf 83417334000) (.leaf 83456132760))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 59 7 32590958400) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 84503699280 (.node 84122766000 (.node 83709465840 (.node 83572529040 (.leaf 83533730280) .empty) (.leaf 83805321600)) (.node 84329104860 (.leaf 84154510440) (.leaf 84467885040))) (.node 84814089360 (.node 84673002960 (.leaf 84607162640) (.leaf 84699735120)) (.node 85124479440 (.leaf 85102308720) (.leaf 85135564800))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 59 7 32590958400) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 83506016880 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 59 7 32590958400) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 81440639280 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 59 7 32590958400) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 77328210960 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 59 7 32590958400) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 86676429840 (.node 85522166730 (.node 85407482160 (.node 85255798320 (.leaf 85202076960) .empty) (.leaf 85434869520)) (.node 86043711600 (.leaf 85641796240) (.leaf 86236710560))) (.node 86831624880 (.node 86765112720 (.node 86715228600 (.leaf 86698600560) .empty) (.leaf 86792826120)) (.node 87064417440 (.leaf 86968561680) (.leaf 87381861840))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 59 7 32590958400) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 88461172800 (.node 88073185200 (.node 87866258480 (.node 87762795120 (.leaf 87588200700) .empty) (.leaf 87932098800)) (.node 88394660640 (.leaf 88383575280) (.leaf 88427916720))) (.node 88900892080 (.node 88669460880 (.leaf 88514894160) (.leaf 88693965360)) (.node 89495806400 (.leaf 89302807440) (.leaf 89654234670))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 59 7 32590958400) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 87452405040 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 59 7 32590958400) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 91021890960 (.node 90323513280 (.node 90090720720 (.node 90051921960 (.leaf 90024208560) .empty) (.leaf 90227657520)) (.node 90711500880 (.leaf 90640957680) (.leaf 90847296540))) (.node 91642671120 (.node 91191194640 (.leaf 91125354320) (.leaf 91332281040)) (.node 91687012560 (.leaf 91653756480) (.leaf 91720268640))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 59 7 32590958400) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 93283304400 (.node 92561903280 (.node 91953061200 (.node 91928556720 (.leaf 91788737040) .empty) (.leaf 92159987920)) (.node 92913330510 (.leaf 92754902240) (.leaf 93233420280))) (.node 93582609120 (.node 93349816560 (.leaf 93311017800) (.leaf 93486753360)) (.node 93900053520 (.leaf 93867133360) (.leaf 93970596720))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 59 7 32590958400) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 91773990000 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 59 7 32590958400) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 89974324440 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 59 7 32590958400) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 95033085840 (.node 94901766960 (.node 94450290480 (.node 94384450160 (.leaf 94280986800) .empty) (.leaf 94591376880)) (.node 94946108400 (.leaf 94912852320) (.leaf 94979364480))) (.node 95898282480 (.node 95212157040 (.leaf 95047832880) (.leaf 95820999120)) (.node 96492516120 (.leaf 96172426350) (.leaf 96542400240))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 59 7 32590958400) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 98160862800 (.node 97365488220 (.node 97159149360 (.node 97126229200 (.leaf 96608912400) .empty) (.leaf 97229692560)) (.node 97643546000 (.leaf 97540082640) (.leaf 97889271480))) (.node 98471252880 (.node 98238460320 (.leaf 98205204240) (.leaf 98306928720)) (.node 99157378320 (.leaf 99080094960) (.leaf 99431522190))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 59 7 32590958400) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 96570113640 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 59 7 32590958400) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 101419958640 (.node 100488788400 (.node 100385325040 (.node 99868008240 (.leaf 99829209480) .empty) (.leaf 100418245200)) (.node 100799178480 (.leaf 100624584060) (.leaf 100902641840))) (.node 101730348720 (.node 101497556160 (.leaf 101464300080) (.leaf 101566024560)) (.node 102195933840 (.leaf 102092470480) (.leaf 102339190800))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 59 7 32590958400) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 103747884240 (.node 103127104080 (.node 103060591920 (.node 102690618030 (.leaf 102576867120) .empty) (.leaf 103088305320)) (.node 103193616240 (.leaf 103165902840) (.leaf 103677341040))) (.node 104161737680 (.node 103915017360 (.leaf 103883679900) (.leaf 104058274320)) (.node 104723395920 (.leaf 104679054480) (.leaf 104756652000))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 59 7 32590958400) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 102370528260 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 59 7 32590958400) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 99801496080 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 59 7 32590958400) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 94106392380 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 59 7 32590958400) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 85168820880 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 59 7 32590958400) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 33341067760 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 59 7 32590958400) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (59 * maximumGapScale : ℕ) 21
      (7 * (maximumGapScale / 10) : ℕ) 26305559280 =
      [0, 6052606560, 10708457760, 10708457760, 43299416160, 43299416160, 43765001280, 58198140000, 58198140000, 62853991200, 62853991200, 69372182880, 78218300160, 97307290080, 97307290080, 102428726400, 109412503200, 123380056800, 123380056800, 136416440160, 136416440160] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 59 7 26305559280 = 32590958400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 59 7 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 59 7 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 59 7 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 59 7 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 59 7 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 59 7 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 59 7 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 59 7 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 59 7 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 59 7 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 59 7 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 59 7 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 59 7 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 59 7 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 59 7 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 59 7 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 59 7 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 59 7 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 59 7 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 59 7 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 59 7 20 phases = true := by
  decide +kernel

theorem exactSample_59_7 :
    ramseyMaxGap ((59 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ)/10) =
      ((32590958400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 59 7 (by decide) 32590958400 26305559280 phases ?_ phasesBound witnessGap
  intro column
  fin_cases column
  · exact cover_0
  · exact cover_1
  · exact cover_2
  · exact cover_3
  · exact cover_4
  · exact cover_5
  · exact cover_6
  · exact cover_7
  · exact cover_8
  · exact cover_9
  · exact cover_10
  · exact cover_11
  · exact cover_12
  · exact cover_13
  · exact cover_14
  · exact cover_15
  · exact cover_16
  · exact cover_17
  · exact cover_18
  · exact cover_19
  · exact cover_20
