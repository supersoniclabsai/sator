import Foundation
import JavaScriptCore

let context = JSContext()!
let test = try String(contentsOfFile: CommandLine.arguments[1], encoding: .utf8)
let data = try String(contentsOfFile: CommandLine.arguments[2], encoding: .utf8)
let result = context.evaluateScript(test + "\nexercise(" + data + ")")
if let error = context.exception {
    FileHandle.standardError.write(Data((error.toString() + "\n").utf8))
    exit(1)
}
print(result!.toInt32())
