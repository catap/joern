package io.joern.c2cpg.parser

import io.joern.c2cpg.parser.CdtParser.HeaderFileParserLanguage
import io.joern.c2cpg.passes.AstCreationPass
import io.shiftleft.utils.IOUtils
import org.eclipse.cdt.core.index.IIndexFileLocation
import org.eclipse.cdt.core.parser.FileContent
import org.eclipse.cdt.internal.core.dom.IIncludeFileResolutionHeuristics
import org.eclipse.cdt.internal.core.parser.IMacroDictionary
import org.eclipse.cdt.internal.core.parser.scanner.InternalFileContent
import org.eclipse.cdt.internal.core.parser.scanner.InternalFileContentProvider

import java.nio.file.Paths

class CustomFileContentProvider(
  headerFileFinder: HeaderFileFinder,
  sourceFile: String,
  accumulator: AstCreationPass.Accumulator
) extends InternalFileContentProvider {

  setIncludeResolutionHeuristics(new IIncludeFileResolutionHeuristics {
    override def findInclusion(include: String, currentFile: String): String = {
      val parent = Paths.get(Option(currentFile).getOrElse(sourceFile)).toAbsolutePath.getParent
      headerFileFinder.find(parent.resolve(include).normalize().toString).orNull
    }
  })

  override def getContentForInclusion(path: String, macroDictionary: IMacroDictionary): InternalFileContent = {
    loadContent(path)
  }

  override def getContentForInclusion(ifl: IIndexFileLocation, astPath: String): InternalFileContent = {
    loadContent(astPath)
  }

  private def loadContent(path: String): InternalFileContent = {
    if (getInclusionExists(path)) {
      updateHeaderFileParserLanguage(path)
      val content = IOUtils.readLinesInFile(Paths.get(path)).mkString("\n").toArray
      FileContent.create(path, false, content).asInstanceOf[InternalFileContent]
    } else null
  }

  private def updateHeaderFileParserLanguage(foundPath: String): Unit = {
    if (FileDefaults.hasCHeaderFileExtension(foundPath)) {
      val currentLanguage = if (FileDefaults.hasCFileExtension(sourceFile)) { HeaderFileParserLanguage.C }
      else { HeaderFileParserLanguage.Cpp }
      accumulator.updateHeaderFileParserLanguage(foundPath, currentLanguage)
    }
  }

}
