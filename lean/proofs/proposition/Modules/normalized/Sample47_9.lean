import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 853572720 (.node 646646000 (.node 439719280 (.node 232792560 (.leaf 25865840) .empty) (.leaf 502341840)) (.node 698377680 (.leaf 669278610) (.leaf 798145920))) (.node 1338557220 (.node 1054413360 (.node 964426320 (.leaf 931170240) .empty) (.leaf 1267426160)) (.node 1474352880 (.leaf 1363499280) (.leaf 1544896080))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 47 9 25278533280) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2310018480 (.node 2070628560 (.node 1862340480 (.node 1775043270 (.leaf 1762572240) .empty) (.leaf 1928852640)) (.node 2238390000 (.leaf 2211529320) (.leaf 2274204240))) (.node 2793510720 (.node 2534852320 (.leaf 2345832720) (.leaf 2603044080)) (.node 2893278960 (.leaf 2871108240) (.leaf 2948705760))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 47 9 25278533280) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1707145440 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 47 9 25278533280) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4023985680 (.node 3491888400 (.node 3300176880 (.node 3110955120 (.leaf 3026303280) .empty) (.leaf 3317293980)) (.node 3802278480 (.leaf 3685882200) (.leaf 3957473520))) (.node 4629985360 (.node 4216131920 (.leaf 4169103120) (.leaf 4423058640)) (.node 4888643760 (.leaf 4836912080) (.leaf 4988412000))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 47 9 25278533280) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 5952838320 (.node 5553765360 (.node 5457692240 (.node 5244679440 (.leaf 5160235080) .empty) (.leaf 5528823300)) (.node 5735162160 (.leaf 5664618960) (.leaf 5897411520))) (.node 6260894640 (.node 5975009040 (.leaf 5965309350) (.leaf 6052606560)) (.node 6428656080 (.leaf 6401795400) (.leaf 6464470320))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 47 9 25278533280) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5043838800 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 47 9 25278533280) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2998915920 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 47 9 25278533280) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 7216569360 (.node 6983776800 (.node 6725118400 (.node 6634587960 (.leaf 6536098800) .empty) (.leaf 6793310160)) (.node 7083545040 (.leaf 7061374320) (.leaf 7138971840))) (.node 7682154480 (.node 7490442960 (.node 7332965640 (.leaf 7301221200) .empty) (.leaf 7507560060)) (.node 7876148280 (.leaf 7829181360) (.leaf 7992544560))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 47 9 25278533280) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 9078909840 (.node 8613324720 (.node 8359369200 (.node 8214251760 (.leaf 8147739600) .empty) (.leaf 8406398000)) (.node 8867280240 (.leaf 8820251440) (.leaf 9012397680))) (.node 9434945520 (.node 9234104880 (.leaf 9178678080) (.leaf 9350501160)) (.node 9736206480 (.leaf 9719089380) (.leaf 9744031440))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 47 9 25278533280) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 8047971360 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 47 9 25278533280) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 10726364880 (.node 10242872640 (.node 10155575430 (.node 10143104400 (.leaf 10087677600) .empty) (.leaf 10165275120)) (.node 10654736400 (.leaf 10592061480) (.leaf 10690550640))) (.node 11174042880 (.node 10824854040 (.leaf 10762179120) (.leaf 10915384480)) (.node 11261340090 (.leaf 11251640400) (.leaf 11273811120))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 47 9 25278533280) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 12238237440 (.node 11872420560 (.node 11680709040 (.node 11491487280 (.leaf 11406835440) .empty) (.leaf 11697826140)) (.node 12066414360 (.leaf 12019447440) (.leaf 12182810640))) (.node 12596664080 (.node 12404517840 (.leaf 12338005680) (.leaf 12549635280)) (.node 25628344560 (.leaf 12803590800) (.leaf 25773462000))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 47 9 25278533280) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 11329237920 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 47 9 25278533280) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 9925428240 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 47 9 25278533280) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 6500284560 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 47 9 25278533280) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 26904168720 (.node 26686492560 (.node 26305559280 (.node 26111565480 (.leaf 25995169200) .empty) (.leaf 26480153700)) (.node 26798531760 (.leaf 26771144400) (.leaf 26848741920))) (.node 27559057680 (.node 27487429200 (.node 27194403600 (.leaf 26926339440) .empty) (.leaf 27523243440)) (.node 27594871920 (.leaf 27585918360) (.leaf 27702314640))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 47 9 25278533280) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 28691683020 (.node 28252551600 (.node 28022404410 (.node 27935107200 (.leaf 27868595040) .empty) (.leaf 28034875440)) (.node 28433948400 (.leaf 28323094800) (.leaf 28530021520))) (.node 28866277440 (.node 28760462640 (.leaf 28743034320) (.leaf 28833021360)) (.node 28999301760 (.leaf 28943874960) (.leaf 29044295280))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 47 9 25278533280) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 27857509680 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 47 9 25278533280) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 29818610640 (.node 29357728400 (.node 29215466280 (.node 29150801680 (.leaf 29128169070) .empty) (.leaf 29295105840)) (.node 29771581840 (.leaf 29564655120) (.leaf 29797447680))) (.node 30301831560 (.node 30030240240 (.leaf 29963728080) (.leaf 30185435280)) (.node 30670419780 (.leaf 30495825360) (.leaf 30863392560))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 47 9 25278533280) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 31776184440 (.node 31493507760 (.node 31094434800 (.node 31039008000 (.leaf 30988797840) .empty) (.leaf 31384669680)) (.node 31713509520 (.leaf 31677695280) (.leaf 31749323760))) (.node 32058861120 (.node 31892580720 (.leaf 31785138000) (.leaf 32047775760)) (.node 32225141520 (.leaf 32125373280) (.leaf 32306434160))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 47 9 25278533280) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 30961410480 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 47 9 25278533280) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 29099070000 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 47 9 25278533280) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 33134141040 (.node 32927214320 (.node 32720287600 (.node 32624214480 (.leaf 32513360880) .empty) (.leaf 32881949100)) (.node 33023287440 (.leaf 32950728720) (.leaf 33056543520))) (.node 33318435150 (.node 33234561360 (.leaf 33189567840) (.leaf 33289336080)) (.node 33754921200 (.leaf 33547994480) (.leaf 33987713760))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 47 9 25278533280) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 35229274080 (.node 34860685860 (.node 34492097640 (.node 34220506320 (.leaf 34153994160) .empty) (.leaf 34686091440)) (.node 35151676560 (.leaf 35053658640) (.leaf 35179063920))) (.node 35617261680 (.node 35480324880 (.leaf 35284700880) (.leaf 35574935760)) (.node 35903775600 (.leaf 35683773840) (.leaf 35939589840))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 47 9 25278533280) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 34008876720 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 47 9 25278533280) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 36633083760 (.node 36249127200 (.node 36082846800 (.node 36011218320 (.leaf 35975404080) .empty) (.leaf 36238041840)) (.node 36496700240 (.leaf 36315639360) (.leaf 36621945360))) (.node 37072215180 (.node 36814480560 (.leaf 36703626960) (.leaf 36910553680)) (.node 37140994800 (.leaf 37117480400) (.leaf 37213553520))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 47 9 25278533280) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 38410772400 (.node 37945187280 (.node 37508701230 (.node 37424827440 (.leaf 37324407120) .empty) (.leaf 37738260560)) (.node 38199142800 (.leaf 38177979840) (.leaf 38344260240))) (.node 38876357520 (.node 38682363720 (.leaf 38614465890) (.leaf 38707053840)) (.node 39050951940 (.leaf 39005686720) (.leaf 39308686560))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 47 9 25278533280) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 37246809600 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 47 9 25278533280) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 35966450520 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 47 9 25278533280) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 32442817680 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 47 9 25278533280) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 25839974160 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 47 9 25278533280) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 40156716600 (.node 39807527760 (.node 39670590960 (.node 39474966960 (.leaf 39419540160) .empty) (.leaf 39765201840)) (.node 40094041680 (.leaf 39874039920) (.leaf 40129855920))) (.node 40439393280 (.node 40273112880 (.node 40201484400 (.leaf 40165670160) .empty) (.leaf 40428307920)) (.node 40686966320 (.leaf 40505905440) (.leaf 40812211440))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 47 9 25278533280) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 41615093520 (.node 41331260880 (.node 41262481260 (.node 41100819760 (.leaf 41004746640) .empty) (.leaf 41307746480)) (.node 41437075680 (.leaf 41403819600) (.leaf 41514673200))) (.node 41928526640 (.node 41698967310 (.leaf 41631069480) (.leaf 41916354480)) (.node 42368245920 (.leaf 42135453360) (.leaf 42380498160))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 47 9 25278533280) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 40893893040 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 47 9 25278533280) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 43498952640 (.node 42897319920 (.node 42601038480 (.node 42534526320 (.leaf 42445843440) .empty) (.leaf 42804731970)) (.node 43195952800 (.leaf 43066623600) (.leaf 43241218020))) (.node 43860857040 (.node 43609806240 (.leaf 43532208720) (.leaf 43665233040)) (.node 43997793840 (.leaf 43955467920) (.leaf 44064306000))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 47 9 25278533280) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 44877232400 (.node 44463378960 (.node 44391750480 (.node 44355936240 (.leaf 44346982680) .empty) (.leaf 44427564720)) (.node 44629659360 (.leaf 44618574000) (.leaf 44696171520))) (.node 45521526960 (.node 45291085840 (.leaf 45084159120) (.leaf 45452747340)) (.node 45627341760 (.leaf 45594085680) (.leaf 45704939280))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 47 9 25278533280) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 44320122000 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 47 9 25278533280) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 42389408880 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 47 9 25278533280) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 46994998050 (.node 46579674960 (.node 46558512000 (.node 46325719440 (.leaf 46106620560) .empty) (.leaf 46570764240)) (.node 46724792400 (.leaf 46636109520) (.leaf 46791304560))) (.node 47431484100 (.node 47256889680 (.node 47123865360 (.leaf 47087586000) .empty) (.leaf 47386218880)) (.node 47722474800 (.leaf 47689218720) (.leaf 47800072320))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 47 9 25278533280) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 48546202320 (.node 48254572080 (.node 48145734000 (.node 48139050960 (.leaf 48051123120) .empty) (.leaf 48188059920)) (.node 48510388080 (.leaf 48352384080) (.leaf 48537248760))) (.node 48808840080 (.node 48617830800 (.leaf 48582016560) (.leaf 48653645040)) (.node 49067498480 (.leaf 48819925440) (.leaf 49274425200))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 47 9 25278533280) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 47855499120 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 47 9 25278533280) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 50515985520 (.node 49817607840 (.node 49740010320 (.node 49711793040 (.leaf 49643013420) .empty) (.leaf 49784351760)) (.node 50011601640 (.leaf 49895205360) (.leaf 50296886640))) (.node 50981570640 (.node 50826375600 (.leaf 50748778080) (.leaf 50915058480)) (.node 51162631520 (.leaf 51097966920) (.leaf 51185264130))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 47 9 25278533280) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 52336000080 (.node 51912740880 (.node 51621750180 (.node 51447155760 (.leaf 51314131440) .empty) (.leaf 51879484800)) (.node 52291028790 (.leaf 51990338400) (.leaf 52329317040))) (.node 52727514840 (.node 52444838160 (.leaf 52378326000) (.leaf 52542650160)) (.node 52772282640 (.leaf 52736468400) (.leaf 52808096880))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 47 9 25278533280) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 51277852080 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 47 9 25278533280) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 49481351920 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 47 9 25278533280) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 45821335560 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 47 9 25278533280) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 54007873920 (.node 53897603760 (.node 53671618000 (.node 53464691280 (.leaf 53257764560) .empty) (.leaf 53833279500)) (.node 53930276400 (.leaf 53902059120) (.leaf 53974617840))) (.node 54939044160 (.node 54487152720 (.node 54201867720 (.leaf 54085471440) .empty) (.leaf 54788413680)) (.node 55105324560 (.leaf 55016641680) (.leaf 55171836720))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 47 9 25278533280) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 56180604480 (.node 55903470480 (.node 55504397520 (.node 55468118160 (.leaf 55375530210) .empty) (.leaf 55637421840)) (.node 56069750880 (.leaf 56044808820) (.leaf 56103006960))) (.node 56568592080 (.node 56481294870 (.leaf 56413397040) (.leaf 56526266160)) (.node 56635104240 (.leaf 56620323760) (.leaf 56732916240))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 47 9 25278533280) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 55352897600 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 47 9 25278533280) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 57861884080 (.node 57241103920 (.node 56998362960 (.node 56962548720 (.leaf 56926734480) .empty) (.leaf 57034177200)) (.node 57499762320 (.leaf 57448030640) (.leaf 57654957360))) (.node 58092325200 (.node 58023545580 (.leaf 57965347440) (.leaf 58087869840)) (.node 58164883920 (.leaf 58120542480) (.leaf 58198140000))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 47 9 25278533280) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 59658384240 (.node 59206907760 (.node 58978679760 (.node 58600236240 (.leaf 58392133800) .empty) (.leaf 59129310240)) (.node 59543163680 (.leaf 59295590640) (.leaf 59656156560))) (.node 60235074900 (.node 59866486680 (.leaf 59694663600) (.leaf 60093736560)) (.node 60293273040 (.leaf 60260016960) (.leaf 60370870560))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 47 9 25278533280) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 58275737520 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 47 9 25278533280) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 56917780920 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 47 9 25278533280) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 61260257520 (.node 61108047000 (.node 60810589840 (.node 60758858160 (.leaf 60671560950) .empty) (.leaf 60923182320)) (.node 61188629040 (.leaf 61152814800) (.leaf 61224443280))) (.node 61690028400 (.node 61431370000 (.leaf 61340839560) (.leaf 61638296720)) (.node 62039217240 (.leaf 61845223440) (.leaf 62052150160))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 47 9 25278533280) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 62790502320 (.node 62388406080 (.node 62310808560 (.node 62282591280 (.leaf 62213811660) .empty) (.leaf 62355150000)) (.node 62582399880 (.leaf 62466003600) (.leaf 62754222960))) (.node 63485856720 (.node 63319576320 (.leaf 63168945840) (.leaf 63397173840)) (.node 63848650320 (.leaf 63846422640) (.leaf 63884929680))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 47 9 25278533280) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 62155613520 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 47 9 25278533280) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 65000855920 (.node 64483539120 (.node 64425340980 (.node 64328344080 (.leaf 64284002640) .empty) (.leaf 64450283040)) (.node 64861827030 (.leaf 64793929200) (.leaf 64949124240))) (.node 65414709360 (.node 65343080880 (.leaf 65298313080) (.leaf 65378895120)) (.node 65531105640 (.leaf 65450523600) (.leaf 65621636080))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 47 9 25278533280) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 66545416080 (.node 66345879600 (.node 66035489520 (.node 65967591690 (.leaf 65880294480) .empty) (.leaf 66242416240)) (.node 66472857360 (.leaf 66404077740) (.leaf 66501074640))) (.node 66944489040 (.node 66656269680 (.leaf 66578672160) (.leaf 66772665960)) (.node 67359211920 (.leaf 66980768400) (.leaf 67509842400))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 47 9 25278533280) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 65828562800 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 47 9 25278533280) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 64056752760 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 47 9 25278533280) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 60603663120 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 47 9 25278533280) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 52843911120 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 47 9 25278533280) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 39341942640 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 47 9 25278533280) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (47 * maximumGapScale : ℕ) 21
      (9 * (maximumGapScale / 10) : ℕ) 63168945840 =
      [0, 2218376160, 3423420000, 10461971520, 12872059200, 17034937920, 17938720800, 27661233600, 28263755520, 34097263200, 34398524160, 36343026720, 42039597600, 44148424320, 44148424320, 69426957600, 71234523360, 84106582560, 86817931200, 92624051520, 94130356320] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 47 9 63168945840 = 25278533280 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 47 9 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 47 9 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 47 9 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 47 9 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 47 9 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 47 9 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 47 9 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 47 9 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 47 9 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 47 9 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 47 9 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 47 9 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 47 9 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 47 9 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 47 9 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 47 9 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 47 9 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 47 9 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 47 9 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 47 9 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 47 9 20 phases = true := by
  decide +kernel

theorem exactSample_47_9 :
    ramseyMaxGap ((47 : ℕ) : ℝ) 21 (((9 : ℕ) : ℝ)/10) =
      ((25278533280 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 47 9 (by decide) 25278533280 63168945840 phases ?_ phasesBound witnessGap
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
