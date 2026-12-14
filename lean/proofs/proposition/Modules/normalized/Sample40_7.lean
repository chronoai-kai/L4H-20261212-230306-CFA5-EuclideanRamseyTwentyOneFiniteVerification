import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 646646000 (.node 362121760 (.node 85765680 (.node 77597520 (.leaf 0) .empty) (.leaf 304421040)) (.node 465585120 (.leaf 387987600) (.leaf 532097280))) (.node 862701840 (.node 698377680 (.leaf 665121600) (.leaf 798145920)) (.node 949077360 (.leaf 931170240) (.leaf 952333200))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 40 7 18830331520) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1895596560 (.node 1629547920 (.node 1587222000 (.leaf 1396755360) (.leaf 1593733680)) (.node 1784742960 (.leaf 1707145440) (.leaf 1862340480))) (.node 2238390000 (.node 2095133040 (.leaf 1903421520) (.leaf 2161645200)) (.node 2427693840 (.leaf 2327925600) (.leaf 2483120640))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 40 7 18830331520) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1215694480 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 40 7 18830331520) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 3534214320 (.node 2948705760 (.node 2767644880 (.leaf 2715913200) (.leaf 2899325520)) (.node 3336693360 (.leaf 3026303280) (.leaf 3344861520))) (.node 3905741840 (.node 3724680960 (.leaf 3621217600) (.leaf 3791193120)) (.node 3957473520 (.leaf 3924217440) (.leaf 4057241760))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 40 7 18830331520) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 4888643760 (.node 4474790320 (.node 4208173200 (.leaf 4190266080) (.leaf 4211429040)) (.node 4846317840 (.leaf 4655851200) (.leaf 4852829520))) (.node 5121436320 (.node 4986661680 (.leaf 4966241280) (.leaf 5043838800)) (.node 5354228880 (.leaf 5162517360) (.leaf 5420741040))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 40 7 18830331520) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 4121797680 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 40 7 18830331520) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2693742480 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 40 7 18830331520) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 6142142160 (.node 5952838320 (.node 5686789680 (.node 5587021440 (.leaf 5535289760) .empty) (.leaf 5742216480)) (.node 6026740720 (.leaf 5975009040) (.leaf 6052606560))) (.node 6340173840 (.node 6207801600 (.leaf 6158421360) (.leaf 6285399120)) (.node 6673386720 (.leaf 6595789200) (.leaf 6793310160))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 40 7 18830331520) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 7467269040 (.node 7216569360 (.node 7164837680 (.leaf 6983776800) (.leaf 7183313280)) (.node 7380893520 (.leaf 7316337600) (.leaf 7449361920))) (.node 8105413680 (.node 7733886160 (.leaf 7470524880) (.leaf 7914947040)) (.node 8147739600 (.leaf 8111925360) (.leaf 8225337120))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 40 7 18830331520) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 6880313440 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 40 7 18830331520) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 8846117280 (.node 8679836880 (.node 8380532160 (.leaf 8302934640) (.leaf 8613324720)) (.node 8756581680 (.leaf 8690922240) (.leaf 8794385600))) (.node 9234104880 (.node 8945885520 (.leaf 8923714800) (.leaf 9211934160)) (.node 9401238000 (.leaf 9311702400) (.leaf 9417517200))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 40 7 18830331520) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 10423933520 (.node 9887557680 (.node 9599269680 (.leaf 9544494960) (.leaf 9854885040)) (.node 10052406000 (.leaf 9932482560) (.leaf 10242872640))) (.node 10639989360 (.node 10475665200 (.leaf 10442409120) (.leaf 10575433440)) (.node 10841482080 (.leaf 10708457760) (.leaf 10992982000))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 40 7 18830331520) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 9466897440 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 40 7 18830331520) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 8245757520 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 40 7 18830331520) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 5497485840 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 40 7 18830331520) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 11938932720 (.node 11562030480 (.node 11406835440 (.node 11371021200 (.leaf 11364509520) .empty) (.leaf 11484432960)) (.node 11817645840 (.leaf 11639628000) (.leaf 11872420560))) (.node 12053481440 (.node 11999398320 (.leaf 11950018080) (.leaf 12015677520)) (.node 12182810640 (.leaf 12105213120) (.leaf 12204981360))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 40 7 18830331520) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 12858365520 (.node 12676613040 (.node 12570798240 (.leaf 12493200720) (.leaf 12660333840)) (.node 12737078640 (.leaf 12725993280) (.leaf 12803590800))) (.node 13269175920 (.node 13146653520 (.leaf 13113980880) (.leaf 13191578400)) (.node 13311501840 (.leaf 13304990160) (.leaf 13501968480))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 40 7 18830331520) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 12471030000 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 40 7 18830331520) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 28500460560 (.node 28245497280 (.node 13967553600 (.leaf 13834529280) (.leaf 28167899760)) (.node 28294877520 (.leaf 28250061840) (.leaf 28426558160))) (.node 28929766320 (.node 28766509200 (.leaf 28711082400) (.leaf 28866277440)) (.node 29032557840 (.leaf 28955813040) (.leaf 29099070000))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 40 7 18830331520) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 29797447680 (.node 29491141680 (.node 29331862560 (.leaf 29298606480) (.leaf 29487057600)) (.node 29600469360 (.leaf 29564655120) (.leaf 29606981040))) (.node 30396057120 (.node 30245125680 (.leaf 30241869840) (.leaf 30263032800)) (.node 30529081440 (.leaf 30495825360) (.leaf 30547557040))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 40 7 18830331520) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 29290781520 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 40 7 18830331520) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 13683029360 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 40 7 18830331520) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 31426995600 (.node 30889782000 (.node 30795130080 (.leaf 30728617920) (.leaf 30806215440)) (.node 31194203040 (.leaf 31116605520) (.leaf 31401129760))) (.node 31685654000 (.node 31509157680 (.leaf 31504593120) (.leaf 31553973360)) (.node 32025605040 (.leaf 31970178240) (.leaf 32125373280))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 40 7 18830331520) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 32823750960 (.node 32557702320 (.node 32291653680 (.leaf 32254702480) (.leaf 32549877360)) (.node 32746153440 (.leaf 32590958400) (.leaf 32750237520))) (.node 33500965680 (.node 32866076880 (.leaf 32859565200) (.leaf 33056543520)) (.node 33522128640 (.leaf 33504221520) (.leaf 33727533840))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 40 7 18830331520) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 32188862160 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 40 7 18830331520) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 34375701360 (.node 33987713760 (.node 33806652880 (.leaf 33788177280) (.leaf 33921201600)) (.node 34065311280 (.leaf 34054225920) (.leaf 34148877840))) (.node 34686091440 (.node 34453298880 (.leaf 34392037680) (.leaf 34660225600)) (.node 34768253520 (.leaf 34763688960) (.leaf 34793534160))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 40 7 18830331520) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 35550749520 (.node 35284700880 (.node 34944749840 (.leaf 34918884000) (.leaf 35229274080)) (.node 35447958000 (.leaf 35384469120) (.leaf 35513798320))) (.node 36082846800 (.node 35850054240 (.leaf 35816798160) (.leaf 36005249280)) (.node 36315639360 (.leaf 36118661040) (.leaf 36548431920))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 40 7 18830331520) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 34813069200 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 40 7 18830331520) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 33754921200 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 40 7 18830331520) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 30662105760 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 40 7 18830331520) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 11174042880 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 40 7 18830331520) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 37246809600 (.node 37014017040 (.node 36781224480 (.node 36763317360 (.leaf 36760061520) .empty) (.leaf 36986629680)) (.node 37065748720 (.leaf 37047273120) (.leaf 37180297440))) (.node 37407973680 (.node 37324407120 (.leaf 37313321760) (.leaf 37394950320)) (.node 37634797200 (.leaf 37446346080) (.leaf 37651133520))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 40 7 18830331520) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 38488369920 (.node 38052630000 (.node 37945187280 (.leaf 37919321440) (.leaf 38027349360)) (.node 38177979840 (.leaf 38072165040) (.leaf 38203845680))) (.node 38772894160 (.node 38643564960 (.leaf 38543796720) (.leaf 38707053840)) (.node 39075894000 (.leaf 38809845360) (.leaf 39109150080))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 40 7 18830331520) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 37712394720 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 40 7 18830331520) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 39962722800 (.node 39574735200 (.node 39292933680 (.leaf 39264345120) (.leaf 39341942640)) (.node 39807527760 (.leaf 39729930240) (.leaf 39833393600))) (.node 40245725520 (.node 40022413200 (.leaf 40019157360) (.leaf 40040320320)) (.node 40439393280 (.leaf 40273112880) (.leaf 40505905440))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 40 7 18830331520) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 41311725840 (.node 40705441920 (.node 40654046160 (.leaf 40583502960) (.leaf 40667069520)) (.node 40971490560 (.leaf 40893893040) (.leaf 41204283120))) (.node 41747465760 (.node 41437075680 (.leaf 41331260880) (.leaf 41462941520)) (.node 41902660800 (.leaf 41802892560) (.leaf 41956382160))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 40 7 18830331520) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 40572417600 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 40 7 18830331520) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 39205005840 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 40 7 18830331520) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 42989026080 (.node 42464101680 (.node 42334989840 (.node 42068941200 (.leaf 42031990000) .empty) (.leaf 42368245920)) (.node 42552029520 (.leaf 42523440960) (.leaf 42601038480))) (.node 43278253200 (.node 43092489440 (.leaf 43066623600) (.leaf 43221818640)) (.node 43299416160 (.leaf 43281509040) (.leaf 43504821360))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 40 7 18830331520) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 44097562080 (.node 43842598800 (.node 43765001280 (.leaf 43698489120) (.leaf 43831513440)) (.node 43926165360 (.leaf 43913142000) (.leaf 43964537760))) (.node 44463378960 (.node 44193829680 (.leaf 44152988880) (.leaf 44230586400)) (.node 44682477840 (.leaf 44570821680) (.leaf 44696171520))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 40 7 18830331520) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 43532208720 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 40 7 18830331520) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 45627341760 (.node 45225245520 (.node 45161756640 (.leaf 45006561600) (.leaf 45215478000)) (.node 45328037040 (.leaf 45291085840) (.leaf 45594085680))) (.node 46170524400 (.node 45782536800 (.leaf 45723197520) (.leaf 45860134320)) (.node 46325719440 (.leaf 46248121920) (.leaf 46480914480))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 40 7 18830331520) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 47223633600 (.node 47024097120 (.node 46791304560 (.leaf 46558512000) (.leaf 46920633760)) (.node 47172237840 (.leaf 47090609280) (.leaf 47185261200))) (.node 47489682240 (.node 47412084720 (.leaf 47356657920) (.leaf 47452925520)) (.node 47829917520 (.leaf 47722474800) (.leaf 47941573680))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 40 7 18830331520) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 46537349040 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 40 7 18830331520) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 44722037360 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 40 7 18830331520) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 41966149680 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 40 7 18830331520) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 48853181520 (.node 48474573840 (.node 48265657440 (.node 48188059920 (.leaf 47981133200) .empty) (.leaf 48420852480)) (.node 48550181680 (.leaf 48484341360) (.leaf 48587132880))) (.node 49094725680 (.node 48982293360 (.leaf 48886437600) (.leaf 49041632640)) (.node 49429620240 (.leaf 49119230160) (.leaf 49507217760))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 40 7 18830331520) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 50431333680 (.node 50159949840 (.node 49796444880 (.leaf 49740010320) (.leaf 50050400400)) (.node 50283192960 (.leaf 50179729600) (.leaf 50349705120))) (.node 50671180560 (.node 50482729440 (.leaf 50444357040) (.leaf 50615753760)) (.node 51089013360 (.leaf 50748778080) (.leaf 51200669520))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 40 7 18830331520) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 49584815280 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 40 7 18830331520) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 51846228720 (.node 51679948320 (.node 51447155760 (.leaf 51240229040) (.leaf 51524753280)) (.node 51743437200 (.leaf 51733669680) (.leaf 51809277520))) (.node 52300728480 (.node 52112277360 (.leaf 52093801760) (.leaf 52145533440)) (.node 52378326000 (.leaf 52353821520) (.leaf 52611118560))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 40 7 18830331520) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 53438825440 (.node 52999106160 (.node 52766313600 (.leaf 52688716080) (.leaf 52947374480)) (.node 53309496240 (.leaf 53231898720) (.leaf 53419045680))) (.node 53874849600 (.node 53690429520 (.leaf 53542288800) (.leaf 53741825280)) (.node 53995621680 (.leaf 53930276400) (.leaf 54007873920))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 40 7 18830331520) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 52644374640 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 40 7 18830331520) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 51214363200 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 40 7 18830331520) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 54992765520 (.node 54499324880 (.node 54459765360 (.leaf 54348109200) (.leaf 54473459040)) (.node 54783849120 (.leaf 54706251600) (.leaf 54939044160))) (.node 55249434240 (.node 55068373360 (.leaf 55002533040) (.leaf 55105324560)) (.node 55371373200 (.leaf 55352897600) (.leaf 55404629280))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 40 7 18830331520) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 56490994560 (.node 56025409440 (.node 55903470480 (.leaf 55870214400) (.leaf 55947811920)) (.node 56258202000 (.leaf 56206470320) (.leaf 56282078160))) (.node 56949525360 (.node 56678141520 (.leaf 56568592080) (.leaf 56801384640)) (.node 57133945440 (.leaf 57000921120) (.leaf 57189372240))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 40 7 18830331520) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 55637421840 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 40 7 18830331520) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 58042944960 (.node 57607205040 (.node 57399994080 (.leaf 57266969760) (.leaf 57584414160)) (.node 57758420720 (.leaf 57732554880) (.leaf 57965347440))) (.node 58327469200 (.node 58251861360 (.leaf 58198140000) (.leaf 58261628880)) (.node 58586127600 (.leaf 58508530080) (.leaf 58611993440))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 40 7 18830331520) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 59541174000 (.node 59162566320 (.node 58896517680 (.leaf 58663725120) (.leaf 59129310240)) (.node 59284505280 (.leaf 59206907760) (.leaf 59465566160))) (.node 60060480480 (.node 59827687920 (.leaf 59750090400) (.leaf 59937237360)) (.node 60393041280 (.leaf 60208621200) (.leaf 60526065600))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 40 7 18830331520) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 58630469040 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 40 7 18830331520) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 57254717520 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 40 7 18830331520) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 54325318320 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 40 7 18830331520) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 47955267360 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 40 7 18830331520) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 36574297760 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 40 7 18830331520) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (40 * maximumGapScale : ℕ) 21
      (7 * (maximumGapScale / 10) : ℕ) 55352897600 =
      [0, 827706880, 5509423920, 10346336000, 11587896320, 13579566000, 21649708080, 23072329280, 28452424000, 29305996720, 31866714880, 31996044080, 32280568320, 36134578480, 36134578480, 54964910000, 58663725120, 69010061120, 74804009280, 77933775920, 91384012720] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 40 7 55352897600 = 18830331520 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 40 7 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 40 7 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 40 7 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 40 7 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 40 7 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 40 7 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 40 7 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 40 7 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 40 7 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 40 7 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 40 7 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 40 7 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 40 7 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 40 7 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 40 7 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 40 7 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 40 7 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 40 7 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 40 7 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 40 7 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 40 7 20 phases = true := by
  decide +kernel

theorem exactSample_40_7 :
    ramseyMaxGap ((40 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ)/10) =
      ((18830331520 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 40 7 (by decide) 18830331520 55352897600 phases ?_ phasesBound witnessGap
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
