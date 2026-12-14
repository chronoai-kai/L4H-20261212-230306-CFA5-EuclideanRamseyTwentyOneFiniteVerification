import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1319157840 (.node 859541760 (.node 631865520 (.node 465585120 (.leaf 232792560) .empty) (.leaf 775975200)) (.node 1105764660 (.leaf 931170240) (.leaf 1110241440))) (.node 1752791040 (.node 1608384960 (.node 1463267520 (.leaf 1354429440) .empty) (.leaf 1629547920)) (.node 1984862880 (.leaf 1978736760) (.leaf 2198596400))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 61 8 29913843960) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3343747680 (.node 2793510720 (.node 2638315680 (.node 2483120640 (.leaf 2327925600) .empty) (.leaf 2656573920)) (.node 3126071520 (.leaf 2851708860) (.leaf 3325608000))) (.node 3957473520 (.node 3525144480 (.leaf 3404591190) (.leaf 3621217600)) (.node 4333523040 (.leaf 4190266080) (.leaf 4356546480))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 61 8 29913843960) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2294669520 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 61 8 29913843960) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5354228880 (.node 5043838800 (.node 4830445620 (.node 4655851200 (.leaf 4584222720) .empty) (.leaf 4834922400)) (.node 5187948480 (.leaf 5079110400) (.leaf 5333065920))) (.node 5923277360 (.node 5703417720 (.leaf 5380094720) (.leaf 5734048320)) (.node 6052606560 (.leaf 6019350480) (.leaf 6207801600))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 61 8 29913843960) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 7285037760 (.node 7050288960 (.node 6850752480 (.node 6518191680 (.leaf 6381254880) .empty) (.leaf 7022575560)) (.node 7129272150 (.leaf 7068428640) (.leaf 7249825440))) (.node 8058204000 (.node 7682154480 (.leaf 7345898560) (.leaf 7914947040)) (.node 8308903680 (.leaf 8225337120) (.leaf 8380532160))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 61 8 29913843960) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6362996640 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 61 8 29913843960) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4500656160 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 61 8 29913843960) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 9744031440 (.node 9078909840 (.node 8803791360 (.node 8768519760 (.leaf 8559603360) .empty) (.leaf 8912629440)) (.node 9428098680 (.leaf 9104775680) (.leaf 9458729280))) (.node 10242872640 (.node 10087677600 (.node 9932482560 (.leaf 9777287520) .empty) (.leaf 10105935840)) (.node 10575433440 (.leaf 10539154080) (.leaf 10747256520))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 61 8 29913843960) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 12033584640 (.node 11406835440 (.node 11009718720 (.node 10853953110 (.leaf 10793109600) .empty) (.leaf 11070579520)) (.node 11782884960 (.leaf 11639628000) (.leaf 11950018080))) (.node 12454401960 (.node 12279807540 (.leaf 12105213120) (.leaf 12437773920)) (.node 12528472320 (.leaf 12493200720) (.leaf 12637310400))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 61 8 29913843960) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 10774969920 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 61 8 29913843960) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 14300114400 (.node 13812358560 (.node 13207914720 (.node 13152779640 (.leaf 12829456640) .empty) (.leaf 13468712400)) (.node 14252077840 (.leaf 13967553600) (.leaf 14263835040))) (.node 14578634070 (.node 14499650880 (.leaf 14471937480) (.leaf 14517790560)) (.node 14795260480 (.leaf 14734399680) (.leaf 15131516400))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 61 8 29913843960) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 16253153280 (.node 15758265600 (.node 15638182560 (.node 15507565920 (.leaf 15364308960) .empty) (.leaf 15674699040)) (.node 16004488500 (.leaf 15829894080) (.leaf 16162454880))) (.node 16877460600 (.node 16528271760 (.leaf 16361991360) (.leaf 16554137600)) (.node 17193393360 (.leaf 16932595680) (.leaf 17430342930))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 61 8 29913843960) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 15256866240 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 61 8 29913843960) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 12803590800 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 61 8 29913843960) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 8555126580 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 61 8 29913843960) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 18981547200 (.node 18196618440 (.node 17988516000 (.node 17976758800 (.leaf 17692234560) .empty) (.leaf 18024795360)) (.node 18459080640 (.leaf 18242471520) (.leaf 18856197360))) (.node 19482946560 (.node 19362863520 (.node 19232246880 (.leaf 19088989920) .empty) (.leaf 19399380000)) (.node 19687599360 (.leaf 19554575040) (.leaf 19709770080))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 61 8 29913843960) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 20918074320 (.node 20252952720 (.node 20020160160 (.node 19977834240 (.leaf 19887135840) .empty) (.leaf 20086672320)) (.node 20602141560 (.leaf 20278818560) (.leaf 20681781120))) (.node 21416915520 (.node 21158257120 (.leaf 21155023890) (.leaf 21261720480)) (.node 21713196960 (.leaf 21701439760) (.leaf 21749476320))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 61 8 29913843960) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 19729169460 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 61 8 29913843960) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 23434451040 (.node 23087544480 (.node 22706228160 (.node 22580878320 (.leaf 22141159040) .empty) (.leaf 22956927840)) (.node 23279256000 (.leaf 23124060960) (.leaf 23412280320))) (.node 23702515200 (.node 23453850420 (.leaf 23448559680) (.leaf 23611816800)) (.node 23811353280 (.leaf 23744841120) (.leaf 23977633680))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 61 8 29913843960) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 25437877920 (.node 24879704850 (.node 24406462080 (.node 24326822520 (.leaf 24003499520) .empty) (.leaf 24642755280)) (.node 24986401440 (.leaf 24882938080) (.leaf 25141596480))) (.node 25865840000 (.node 25645980360 (.leaf 25474157280) (.leaf 25762376640)) (.node 26305559280 (.leaf 26180209440) (.leaf 26430909120))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 61 8 29913843960) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 23991327360 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 61 8 29913843960) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 21921299400 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 61 8 29913843960) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 27336497760 (.node 27136961280 (.node 26848741920 (.node 26812225440 (.leaf 26681608800) .empty) (.leaf 27003936960)) (.node 27173240640 (.leaf 27159132000) (.leaf 27178531380))) (.node 27716008320 (.node 27469522080 (.leaf 27427196160) (.leaf 27536034240)) (.node 28051503480 (.leaf 27728180480) (.leaf 28155647520))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 61 8 29913843960) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 29370661320 (.node 29162558880 (.node 28866277440 (.node 28711082400 (.leaf 28607619040) .empty) (.leaf 29157268140)) (.node 29198838240 (.leaf 29176667520) (.leaf 29331862560))) (.node 30030240240 (.node 29590520960 (.leaf 29487057600) (.leaf 29904890400)) (.node 30406289760 (.leaf 30155590080) (.leaf 30573422880))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 61 8 29913843960) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 28604385810 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 61 8 29913843960) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 31349398080 (.node 30903212340 (.node 30883812960 (.node 30861642240 (.leaf 30728617920) .empty) (.leaf 30897921600)) (.node 31151877120 (.leaf 31061178720) (.leaf 31194203040))) (.node 32329066770 (.node 31452861440 (.leaf 31440689280) (.leaf 31880328480)) (.node 32344472160 (.leaf 32332300000) (.leaf 32435763360))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 61 8 29913843960) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 33629571360 (.node 32923519200 (.node 32887239840 (.node 32881949100 (.leaf 32723982720) .empty) (.leaf 32901348480)) (.node 33095342280 (.leaf 33056543520) (.leaf 33211738560))) (.node 67829932170 (.node 67613305760 (.leaf 33754921200) (.leaf 67709378880)) (.node 67908915360 (.leaf 67890775680) (.leaf 68108451840))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 61 8 29913843960) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 32590958400 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 61 8 29913843960) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 30689819160 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 61 8 29913843960) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 26654748120 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 61 8 29913843960) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 17537039520 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 61 8 29913843960) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 69255786600 (.node 68751402720 (.node 68577949440 (.node 68492744320 (.leaf 68441012640) .empty) (.leaf 68596207680)) (.node 69035926960 (.leaf 68906597760) (.leaf 69249660480))) (.node 69626138400 (.node 69481732320 (.node 69475646240 (.leaf 69372182880) .empty) (.leaf 69604975440)) (.node 69873582240 (.leaf 69771255840) (.leaf 69880093920))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 61 8 29913843960) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 71337986720 (.node 70602657840 (.node 70374981600 (.node 70128758700 (.leaf 70124281920) .empty) (.leaf 70458548160)) (.node 70768938240 (.leaf 70681641030) (.leaf 71234523360))) (.node 71932901040 (.node 71615456640 (.leaf 71434059840) (.leaf 71633596320)) (.node 72165693600 (.leaf 72107495460) (.leaf 72217425280))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 61 8 29913843960) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 69915365520 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 61 8 29913843960) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 73329656400 (.node 73096863840 (.node 72980467560 (.node 72631278720 (.leaf 72476083680) .empty) (.leaf 72998845920)) (.node 73206413280 (.leaf 73200327200) (.leaf 73296400320))) (.node 73640046480 (.node 73495936800 (.leaf 73350819360) (.leaf 73598263200)) (.node 73853439660 (.leaf 73848962880) (.leaf 74099662560))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 61 8 29913843960) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 75340137600 (.node 74959204320 (.node 74406321990 (.node 74327338800 (.leaf 74183229120) .empty) (.leaf 74493619200)) (.node 75086182080 (.leaf 75062667680) (.leaf 75158740800))) (.node 75890374560 (.node 75657582000 (.leaf 75358277280) (.leaf 75832176420)) (.node 76045569600 (.leaf 75942106240) (.leaf 76200764640))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 61 8 29913843960) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 74110196160 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 61 8 29913843960) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 72320888640 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 61 8 29913843960) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 77075500320 (.node 76925008160 (.node 76723526880 (.node 76705148520 (.leaf 76511154720) .empty) (.leaf 76821544800)) (.node 77021081280 (.leaf 76931094240) (.leaf 77054337360))) (.node 77834877120 (.node 77364727440 (.node 77322944160 (.leaf 77220617760) .empty) (.leaf 77573643840)) (.node 78024306360 (.leaf 77907910080) (.leaf 78052019760))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 61 8 29913843960) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 79666787200 (.node 78883421760 (.node 78787348640 (.node 78683885280 (.leaf 78218300160) .empty) (.leaf 78810863040)) (.node 79382262960 (.leaf 79064818560) (.leaf 79556857380))) (.node 80429829480 (.node 80080640640 (.leaf 79770250560) (.leaf 80235835680)) (.node 80546225760 (.leaf 80472712320) (.leaf 80745762240))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 61 8 29913843960) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 78131002950 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 61 8 29913843960) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 81748987320 (.node 81089408400 (.node 80945298720 (.node 80800181280 (.leaf 80796925440) .empty) (.leaf 81047625120)) (.node 81559558080 (.leaf 81298324800) (.leaf 81632591040))) (.node 82408566240 (.node 81855683910 (.leaf 81776700720) (.leaf 81942981120)) (.node 82512029600 (.leaf 82463340960) (.leaf 82535544000))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 61 8 29913843960) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 83960516640 (.node 83439504720 (.node 83281538340 (.node 83106943920 (.leaf 82789499520) .empty) (.leaf 83391468160)) (.node 83494931520 (.leaf 83456132760) (.leaf 83805321600))) (.node 84470443200 (.node 84197393280 (.leaf 84154510440) (.leaf 84270906720)) (.node 84524862240 (.leaf 84521606400) (.leaf 84669979680))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 61 8 29913843960) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 82608102720 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 61 8 29913843960) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 80779018320 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 61 8 29913843960) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 76355959680 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 61 8 29913843960) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 85667662080 (.node 85357272000 (.node 85253808640 (.node 85023005760 (.leaf 84814089360) .empty) (.leaf 85284239040)) (.node 85501381680 (.leaf 85473668280) (.leaf 85580364870))) (.node 86260224960 (.node 86188021920 (.node 86133247200 (.leaf 85978052160) .empty) (.leaf 86236710560)) (.node 86831624880 (.leaf 86332783680) (.leaf 87006219300))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 61 8 29913843960) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 88249543200 (.node 87946578720 (.node 87685197600 (.node 87530002560 (.leaf 87164185680) .empty) (.leaf 87879191400)) (.node 88195124160 (.leaf 87995587680) (.leaf 88246287360))) (.node 88538770320 (.node 88432073730 (.leaf 88394660640) (.leaf 88496987040)) (.node 89081952960 (.leaf 88978489600) (.leaf 89198349240))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 61 8 29913843960) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 87116149120 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 61 8 29913843960) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 90816485760 (.node 89984905920 (.node 89912702880 (.node 89857928160 (.leaf 89702733120) .empty) (.leaf 89961391520)) (.node 90556305840 (.leaf 90057464640) (.leaf 90730900260))) (.node 91409878560 (.node 90888866640 (.leaf 90840830080) (.leaf 91254683520)) (.node 91671259680 (.leaf 91603872360) (.leaf 91720268640))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 61 8 29913843960) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 93142889840 (.node 92263451280 (.node 92156754690 (.node 91974224160 (.leaf 91970968320) .empty) (.leaf 92221668000)) (.node 92923030200 (.leaf 92703170560) (.leaf 93117024000))) (.node 93686072480 (.node 93582609120 (.leaf 93427414080) (.leaf 93637383840)) (.node 93782145600 (.leaf 93709586880) (.leaf 94280986800))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 61 8 29913843960) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 91919805120 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 61 8 29913843960) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 89392343040 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 61 8 29913843960) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 95644486080 (.node 95134559520 (.node 94613547600 (.node 94565511040 (.leaf 94541166720) .empty) (.leaf 94979364480)) (.node 95420445120 (.leaf 95328553320) (.leaf 95444949600))) (.node 95946348960 (.node 95698905120 (.leaf 95695649280) (.leaf 95881435650)) (.node 96647711160 (.leaf 95988132240) (.leaf 96841704960))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 61 8 29913843960) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 98290192000 (.node 97656478920 (.node 97434267840 (.node 97307290080 (.leaf 97152095040) .empty) (.leaf 97506826560)) (.node 98180262180 (.leaf 98005667760) (.leaf 98265847680))) (.node 99169630560 (.node 99053234280 (.leaf 98338228560) (.leaf 99145126080)) (.node 99606116610 (.leaf 99420330240) (.leaf 99712813200))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 61 8 29913843960) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 96867570800 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 61 8 29913843960) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 101031971040 (.node 100592251760 (.node 100372392120 (.node 100333593360 (.leaf 100158998940) .empty) (.leaf 100566385920)) (.node 100876776000 (.leaf 100832434560) (.leaf 100904993280))) (.node 101730348720 (.node 101231507520 (.leaf 101158948800) (.leaf 101691549960)) (.node 101990528640 (.leaf 101904943140) (.leaf 102014872960))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 61 8 29913843960) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 103883679900 (.node 103330797570 (.node 102894311520 (.node 102643611840 (.leaf 102351128880) .empty) (.leaf 103145011200)) (.node 103725713520 (.leaf 103437494160) (.leaf 103773750080))) (.node 104557115520 (.node 104097073080 (.leaf 104058274320) (.leaf 104291066880)) (.node 104629674240 (.leaf 104601456960) (.leaf 104756652000))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 61 8 29913843960) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 102062909520 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 61 8 29913843960) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 100049069120 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 61 8 29913843960) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 94455581220 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 61 8 29913843960) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 84772306080 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 61 8 29913843960) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 68382814500 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 61 8 29913843960) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (61 * maximumGapScale : ℕ) 21
      (8 * (maximumGapScale / 10) : ℕ) 91603872360 =
      [0, 0, 1280359080, 18739801080, 19787367600, 29797447680, 33754921200, 34569695160, 45045360360, 45627341760, 48537248760, 52611118560, 52960307400, 56452195800, 56568592080, 63435972600, 93349816560, 93349816560, 119538979560, 121052131200, 134437703400] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 61 8 91603872360 = 29913843960 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 61 8 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 61 8 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 61 8 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 61 8 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 61 8 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 61 8 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 61 8 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 61 8 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 61 8 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 61 8 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 61 8 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 61 8 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 61 8 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 61 8 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 61 8 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 61 8 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 61 8 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 61 8 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 61 8 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 61 8 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 61 8 20 phases = true := by
  decide +kernel

theorem exactSample_61_8 :
    ramseyMaxGap ((61 : ℕ) : ℝ) 21 (((8 : ℕ) : ℝ)/10) =
      ((29913843960 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 61 8 (by decide) 29913843960 91603872360 phases ?_ phasesBound witnessGap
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
