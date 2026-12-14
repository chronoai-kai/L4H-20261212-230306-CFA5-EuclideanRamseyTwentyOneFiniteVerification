import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1241560320 (.node 563603040 (.node 399072960 (.node 116396280 (.leaf 0) .empty) (.leaf 465585120)) (.node 620780160 (.leaf 565353360) (.leaf 1034633600))) (.node 1820014560 (.node 1777688640 (.leaf 1448487040) (.leaf 1804142340)) (.node 2245763520 (.leaf 1862340480) (.leaf 2327925600))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 65 96 31925836800) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3491888400 (.node 2820898080 (.node 2629186560 (.node 2593974240 (.leaf 2437475040) .empty) (.leaf 2706213510)) (.node 3325608000 (.leaf 3259095840) (.leaf 3414290880))) (.node 4319595280 (.node 4057241760 (.leaf 3608284680) (.leaf 4190266080)) (.node 4655851200 (.leaf 4393959570) (.leaf 4733448720))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 65 96 31925836800) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2366724360 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 65 96 31925836800) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5858612760 (.node 5296030740 (.node 5248414080 (.node 4888643760 (.leaf 4811046240) .empty) (.leaf 5290740000)) (.node 5520509280 (.leaf 5439994560) (.leaf 5587021440))) (.node 6285399120 (.node 6207801600 (.leaf 6052606560) (.leaf 6252143040)) (.node 6776850080 (.leaf 6362996640) (.leaf 6983776800))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 65 96 31925836800) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 15575938560 (.node 15031748160 (.node 14898723840 (.leaf 14865467760) (.leaf 14976321360)) (.node 15533612640 (.leaf 15390174800) (.leaf 15538903380))) (.node 16295479200 (.node 15829894080 (.leaf 15618264480) (.leaf 16217881680)) (.node 16440974550 (.leaf 16328735280) (.leaf 16491515040))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 65 96 31925836800) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 14549535000 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 65 96 31925836800) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4788875520 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 65 96 31925836800) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 18468209760 (.node 17792002800 (.node 17433576160 (.node 17343045720 (.leaf 17226649440) .empty) (.leaf 17692234560)) (.node 18054356320 (.leaf 17847429600) (.leaf 18261283040))) (.node 19030791780 (.node 18675136480 (.leaf 18623404800) (.leaf 19004338080)) (.node 19088989920 (.leaf 19046664000) (.leaf 19244184960))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 65 96 31925836800) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 20552257440 (.node 20020160160 (.node 19554575040 (.leaf 19321782480) (.leaf 19593373800)) (.node 20239259040 (.leaf 20047547520) (.leaf 20430970560))) (.node 21132391280 (.node 20640940320 (.leaf 20622682080) (.leaf 20718537840)) (.node 21416915520 (.leaf 21367906560) (.leaf 21620609010))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 65 96 31925836800) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 19255270320 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 65 96 31925836800) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 22813670880 (.node 22406283900 (.node 22115293200 (.node 22015524960 (.leaf 21960098160) .empty) (.leaf 22181805360)) (.node 22475063520 (.leaf 22432737600) (.leaf 22522680180))) (.node 23308355070 (.node 23175792640 (.leaf 22968865920) (.leaf 23279256000)) (.node 23512048560 (.leaf 23478792480) (.leaf 23589646080))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 65 96 31925836800) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 24908803920 (.node 24210426240 (.node 24003499520 (.leaf 23796572800) (.leaf 24094029960)) (.node 24455471040 (.leaf 24417352960) (.leaf 24831206400))) (.node 25335590280 (.node 24986401440 (.leaf 24942060000) (.leaf 25141596480)) (.node 25673693760 (.leaf 25607181600) (.leaf 25861137120))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 65 96 31925836800) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 23744841120 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 65 96 31925836800) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 21843701880 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 65 96 31925836800) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 16495015680 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 65 96 31925836800) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 27585918360 (.node 26460754320 (.node 26383156800 (.node 25945788960 (.leaf 25903463040) .empty) (.leaf 26405327520)) (.node 27136961280 (.leaf 26538351840) (.leaf 27469522080))) (.node 28487989530 (.node 27868595040 (.leaf 27702314640) (.leaf 27935107200)) (.node 28711082400 (.leaf 28600228800) (.leaf 28918009120))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 65 96 31925836800) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 29681051400 (.node 29374188480 (.node 29289536640 (.node 29273664420 (.leaf 29140151040) .empty) (.leaf 29331862560)) (.node 29523574080 (.leaf 29390060700) (.leaf 29538789280))) (.node 30159569440 (.node 29952642720 (.leaf 29745716000) (.leaf 30063496320)) (.node 30573422880 (.leaf 30175735590) (.leaf 30728617920))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 65 96 31925836800) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 28948439520 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 65 96 31925836800) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 32760262080 (.node 32125373280 (.node 31194203040 (.node 31077806760 (.leaf 30961410480) .empty) (.leaf 31526763840)) (.node 32258397600 (.leaf 32202970800) (.leaf 32419427040))) (.node 33056543520 (.node 32802588000 (.leaf 32765552820) (.leaf 32990031360)) (.node 33522128640 (.leaf 33328134840) (.leaf 33677323680))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 65 96 31925836800) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 34918884000 (.node 34453298880 (.node 33832518720 (.leaf 33754921200) (.leaf 34246372160)) (.node 34660225600 (.leaf 34569695160) (.leaf 34867152320))) (.node 35184932640 (.node 35074079040 (.leaf 35018652240) (.leaf 35151676560)) (.node 35384469120 (.leaf 35355370050) (.leaf 35487932480))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 65 96 31925836800) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 33721665120 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 65 96 31925836800) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 30795130080 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 65 96 31925836800) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 36648200160 (.node 36315639360 (.node 36230987520 (.node 36188661600 (.leaf 35850054240) .empty) (.leaf 36257441220)) (.node 36481919760 (.leaf 36470834400) (.leaf 36548431920))) (.node 37295818560 (.node 36820023240 (.leaf 36781224480) (.leaf 37246809600)) (.node 37945187280 (.leaf 37849331520) (.leaf 38022784800))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 65 96 31925836800) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 39408454800 (.node 38643564960 (.node 38232754560 (.leaf 38111467680) (.leaf 38424466080)) (.node 39109150080 (.leaf 39070351320) (.leaf 39341942640))) (.node 39632933340 (.node 39574735200 (.leaf 39419540160) (.leaf 39617061120)) (.node 39701712960 (.leaf 39659387040) (.leaf 39988588640))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 65 96 31925836800) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 38041043040 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 65 96 31925836800) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 40871722320 (.node 40609368800 (.node 40402442080 (.node 40383383040 (.leaf 40195515360) .empty) (.leaf 40535004510)) (.node 40738698000 (.leaf 40705441920) (.leaf 40816295520))) (.node 41437075680 (.node 41230148960 (.leaf 40971490560) (.leaf 41320679400)) (.node 42222750570 (.leaf 42168709440) (.leaf 42334989840))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 65 96 31925836800) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 43273550320 (.node 43045460640 (.node 42562239720 (.leaf 42445843440) (.leaf 42833831040)) (.node 43124821740 (.leaf 43087786560) (.leaf 43130112480))) (.node 43798257360 (.node 43687403760 (.leaf 43631976960) (.leaf 43765001280)) (.node 44812567800 (.leaf 44696171520) (.leaf 45095244480))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 65 96 31925836800) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 42368245920 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 65 96 31925836800) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 40040320320 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 65 96 31925836800) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 35694859200 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 65 96 31925836800) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 25898172300 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 65 96 31925836800) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 46516186080 (.node 45937731840 (.node 45730805120 (.node 45316951680 (.leaf 45259774560) .empty) (.leaf 45826878240)) (.node 46351585280 (.leaf 46144658560) (.leaf 46500313860))) (.node 46972365440 (.node 46750223520 (.leaf 46558512000) (.leaf 46941935040)) (.node 47062895880 (.leaf 47024097120) (.leaf 47133646560))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 65 96 31925836800) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 48347339040 (.node 48021779520 (.node 47402385030 (.node 47325358080 (.leaf 47290145760) .empty) (.leaf 47955267360)) (.node 48188059920 (.leaf 48110462400) (.leaf 48304456200))) (.node 49015766800 (.node 48753413280 (.leaf 48420852480) (.leaf 48886437600)) (.node 49352022720 (.leaf 49090131090) (.leaf 49429620240))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 65 96 31925836800) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 47179292160 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 65 96 31925836800) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 50748778080 (.node 49992202260 (.node 49944585600 (.node 49584815280 (.leaf 49507217760) .empty) (.leaf 49986911520)) (.node 50283192960 (.leaf 50216680800) (.leaf 50554784280))) (.node 51059168160 (.node 50948314560 (.leaf 50903973120) (.leaf 50981570640)) (.node 51679948320 (.leaf 51473021600) (.leaf 51886875040))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 65 96 31925836800) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 53367694380 (.node 52805112360 (.node 52411582080 (.leaf 52378326000) (.leaf 52611118560)) (.node 53143215840 (.leaf 53076703680) (.leaf 53223730560))) (.node 53775081360 (.node 53415311040 (.leaf 53372985120) (.leaf 53457636960)) (.node 53874849600 (.leaf 53852678880) (.leaf 53930276400))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 65 96 31925836800) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 52300728480 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 65 96 31925836800) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 49485047040 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 65 96 31925836800) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 55651115520 (.node 55171836720 (.node 54757983280 (.node 54606483360 (.leaf 54473459040) .empty) (.leaf 55055440440)) (.node 55338117120 (.leaf 55249434240) (.leaf 55404629280))) (.node 56226250080 (.node 55870214400 (.leaf 55842827040) (.leaf 56034538560)) (.node 56311295040 (.leaf 56297000760) (.leaf 56335799520))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 65 96 31925836800) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 57629091520 (.node 56859582780 (.node 56801384640 (.leaf 56646189600) (.leaf 56843710560)) (.node 57215238080 (.leaf 56886036480) (.leaf 57422164800))) (.node 58264652160 (.node 58098371760 (.leaf 58042944960) (.leaf 58198140000)) (.node 58663725120 (.leaf 58547328840) (.leaf 59449400010))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 65 96 31925836800) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 56635104240 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 65 96 31925836800) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 60314436000 (.node 60060480480 (.node 59727919680 (.node 59672492880 (.leaf 59594895360) .empty) (.leaf 59944084200)) (.node 60235074900 (.leaf 60086346320) (.leaf 60272110080))) (.node 60991650720 (.node 60526065600 (.leaf 60351471180) (.leaf 60914053200)) (.node 61137146070 (.leaf 61024906800) (.leaf 61187686560))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 65 96 31925836800) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 63371308000 (.node 62488174320 (.node 62321893920 (.leaf 62039217240) (.leaf 62388406080)) (.node 62957454560 (.leaf 62543601120) (.leaf 63164381280))) (.node 63785161440 (.node 63726963300 (.leaf 63700509600) (.leaf 63742835520)) (.node 63951441840 (.leaf 63940356480) (.leaf 64017954000))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 65 96 31925836800) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 61922820960 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 65 96 31925836800) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 59561639280 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 65 96 31925836800) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 54269765550 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 65 96 31925836800) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 65248428960 (.node 64743719040 (.node 64552007520 (.node 64289545320 (.leaf 64275251040) .empty) (.leaf 64716331680)) (.node 65127142080 (.leaf 64935430560) (.leaf 65181916800))) (.node 65828562800 (.node 65414709360 (.leaf 65337111840) (.leaf 65531105640)) (.node 66316780530 (.leaf 66113087040) (.leaf 66656269680))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 65 96 31925836800) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 67443330240 (.node 67128909120 (.node 66811464720 (.leaf 66733867200) (.leaf 67102455420)) (.node 67213560960 (.leaf 67171235040) (.leaf 67218851700))) (.node 67871964160 (.node 67665037440 (.leaf 67509842400) (.leaf 67781433720)) (.node 68004526590 (.leaf 67975427520) (.leaf 68174964000))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 65 96 31925836800) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 66711696480 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 65 96 31925836800) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 69638231520 (.node 69113524480 (.node 68699671040 (.node 68492744320 (.leaf 68285817600) .empty) (.leaf 68906597760)) (.node 69527377920 (.leaf 69151642560) (.leaf 69604975440))) (.node 70303353120 (.node 69837768000 (.leaf 69682572960) (.leaf 70031761800)) (.node 70557308640 (.leaf 70369865280) (.leaf 70594343820))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 65 96 31925836800) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 71700108480 (.node 71101499040 (.node 71001730800 (.leaf 70641960480) (.leaf 71079328320)) (.node 71234523360 (.leaf 71156925840) (.leaf 71570779280))) (.node 72282089880 (.node 72165693600 (.leaf 71833132800) (.leaf 72239207040)) (.node 72564766560 (.leaf 72398486160) (.leaf 72631278720))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 65 96 31925836800) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 70599634560 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 65 96 31925836800) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 68208220080 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 65 96 31925836800) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 74086232220 (.node 73644611040 (.node 73452899520 (.node 73407253920 (.leaf 73296400320) .empty) (.leaf 73614180640)) (.node 74028034080 (.leaf 73836322560) (.leaf 74070360000))) (.node 74759667840 (.node 74441887520 (.leaf 74234960800) (.leaf 74648814240)) (.node 75075600600 (.leaf 74855740960) (.leaf 75269594400))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 65 96 31925836800) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 77115598560 (.node 76222935360 (.node 75773978280 (.leaf 75491301600) (.leaf 75890374560)) (.node 76899142320 (.leaf 76821544800) (.leaf 76954569120))) (.node 77752715040 (.node 77461724340 (.leaf 77456433600) (.leaf 77498759520)) (.node 78218300160 (.leaf 78024306360) (.leaf 78251556240))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 65 96 31925836800) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 75424789440 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 65 96 31925836800) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 79847848080 (.node 79356397120 (.node 79149470400 (.node 78417836640 (.leaf 78373495200) .empty) (.leaf 79265866680)) (.node 79714823760 (.leaf 79615055520) (.leaf 79770250560))) (.node 80184104000 (.node 79977177280 (.leaf 79881104160) (.leaf 80051541570)) (.node 80391030720 (.leaf 80203163040) (.leaf 80546225760))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 65 96 31925836800) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 81244603440 (.node 80969484960 (.node 80927159040 (.leaf 80884833120) (.leaf 80953612740)) (.node 81167005920 (.leaf 81011810880) (.leaf 81178091280))) (.node 81942981120 (.node 81477396000 (.leaf 81344371680) (.leaf 81516194760)) (.node 82545503040 (.leaf 82353791520) (.leaf 82641358800))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 65 96 31925836800) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 80597957440 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 65 96 31925836800) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 78363795510 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 65 96 31925836800) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 73184161050 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 65 96 31925836800) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 64250746560 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 65 96 31925836800) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 45161756640 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 65 96 31925836800) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (65 * maximumGapScale : ℕ) 21
      (96 * (maximumGapScale / 10) : ℕ) 27136961280 =
      [0, 7648898400, 11972188800, 17093625120, 20086672320, 23678328960, 40572417600, 41703124320, 48620388960, 50881802400, 62188869600, 63984697920, 66179599200, 76821544800, 81942981120, 87796051200, 91853292960, 101830116960, 107217601920, 139143438720, 139143438720] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 65 96 27136961280 = 31925836800 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 65 96 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 65 96 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 65 96 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 65 96 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 65 96 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 65 96 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 65 96 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 65 96 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 65 96 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 65 96 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 65 96 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 65 96 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 65 96 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 65 96 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 65 96 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 65 96 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 65 96 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 65 96 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 65 96 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 65 96 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 65 96 20 phases = true := by
  decide +kernel

theorem exactSample_65_96 :
    ramseyMaxGap ((65 : ℕ) : ℝ) 21 (((96 : ℕ) : ℝ)/10) =
      ((31925836800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 65 96 (by decide) 31925836800 27136961280 phases ?_ phasesBound witnessGap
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
